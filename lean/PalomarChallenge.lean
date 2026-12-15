/-
  PalomarChallenge.lean
  Standalone zero-Mathlib Lean 4.35.0 formal challenge specifying the 20 target
  theorems for the real Grothendieck constant lower bound (C_10a):

      K_G^R  >  250000000000 / 140983471389  >  1.77325751406846.

  Companion Zenodo archive: https://doi.org/10.5281/zenodo.25249485
-/
module

@[expose] public section

namespace C10aGrothendieckCore

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  sorry

theorem int_mul_nonneg_of_three {a b c : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a * b * c := by
  sorry

theorem central_interval_inner_nonneg {w mu b : Int}
    (hw : mu ≤ w) (hb : b ≤ 1) : 0 ≤ (w - mu) * (1 - b) := by
  sorry

theorem central_interval_outer_nonneg {w mu b : Int}
    (hw : w ≤ mu) (hb : 0 ≤ b) : 0 ≤ (w - mu) * (0 - b) := by
  sorry

theorem tail_schur_complement_identity (e c tau2 t s : Int) :
    (e + c * tau2) * (e * (s * s) + c * tau2 * ((t + s) * (t + s))) - e * c * tau2 * (t * t)
      = ((e + c * tau2) * s + c * tau2 * t) * ((e + c * tau2) * s + c * tau2 * t) := by
  sorry

theorem tail_schur_complement_scalar_ineq (e c tau2 t s : Int) :
    e * c * tau2 * (t * t)
      ≤ (e + c * tau2) * (e * (s * s) + c * tau2 * ((t + s) * (t + s))) := by
  sorry

theorem tail_schur_complement_cauchy_schwarz {e c tau2 Ntail t s : Int}
    (he : 0 ≤ e) (hc : 0 ≤ c) (htau : 0 ≤ tau2) (hcs : s * s ≤ tau2 * Ntail) :
    e * c * tau2 * (t * t)
      ≤ (e + c * tau2) * (e * tau2 * Ntail + c * tau2 * ((t + s) * (t + s))) := by
  sorry

theorem bridge_square_loss_identity (D t u di dj z zi zj v : Int) :
    D * D * u * di * di * dj * ((z - zi) * (z - zi))
    + D * D * t * di * dj * dj * ((z - zj) * (z - zj))
    - t * u * (2 * D * di * dj * v * (zi - zj) - v * v * (t * dj + u * di))
    = u * dj * ((D * di * (z - zi) + t * v) * (D * di * (z - zi) + t * v))
      + t * di * ((D * dj * (z - zj) - u * v) * (D * dj * (z - zj) - u * v)) := by
  sorry

theorem bridge_square_loss_ineq {D t u di dj z zi zj v : Int}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hdi : 0 ≤ di) (hdj : 0 ≤ dj) :
    t * u * (2 * D * di * dj * v * (zi - zj) - v * v * (t * dj + u * di))
      ≤ D * D * u * di * di * dj * ((z - zi) * (z - zi))
        + D * D * t * di * dj * dj * ((z - zj) * (z - zj)) := by
  sorry

theorem cubic_monomial_to_bernstein_exact (D s u c0 c1 c2 c3 : Int) (hsu : s + u = D) :
    3 * (c0 * (D * D * D) + c1 * (D * D * s) + c2 * (D * s * s) + c3 * (s * s * s))
      = (u * u * u) * (3 * c0)
        + 3 * s * (u * u) * (3 * c0 + c1)
        + 3 * (s * s) * u * (3 * c0 + 2 * c1 + c2)
        + (s * s * s) * (3 * c0 + 3 * c1 + 3 * c2 + 3 * c3) := by
  sorry

theorem cubic_bernstein_convex_hull_bound {D s u B0 B1 B2 B3 M : Int}
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hsu : s + u = D)
    (h0 : B0 ≤ M) (h1 : B1 ≤ M) (h2 : B2 ≤ M) (h3 : B3 ≤ M) :
    (u * u * u) * B0 + 3 * s * (u * u) * B1 + 3 * (s * s) * u * B2 + (s * s * s) * B3
      ≤ (D * D * D) * M := by
  sorry

inductive FourSign where
  | hp | hm | kp | km
deriving DecidableEq

def FourSign.h : FourSign → Int
  | .hp => 1 | .hm => -1 | .kp => 0 | .km => 0

def FourSign.k : FourSign → Int
  | .hp => 0 | .hm => 0 | .kp => 1 | .km => -1

theorem four_parity_repair_bound (p q : FourSign) (e0 e1 e2 e3 D : Int)
    (hDe0 : e0 - e1 ≤ D) (hDe2 : e2 - e1 ≤ D) (hDe3 : e3 - e1 ≤ D)
    (hDsum : e0 + e1 + e2 + e3 - 4 * e1 ≤ 2 * D) :
    e0 * ((p.h + q.h) * (p.h + q.h))
    + e1 * ((p.h - q.h) * (p.h - q.h))
    + e2 * ((p.k + q.k) * (p.k + q.k))
    + e3 * ((p.k - q.k) * (p.k - q.k))
      ≤ 4 * e1 + D * (4 - 2 * Int.natAbs (p.h - q.h)) := by
  sorry

def cycDist (N i j : Nat) : Nat :=
  let d := if i ≤ j then j - i else i - j
  if d ≤ N - d then d else N - d

def countDist3Of7 (i j k d : Nat) : Nat :=
  (if cycDist 7 i j == d then 1 else 0)
  + (if cycDist 7 i k == d then 1 else 0)
  + (if cycDist 7 j k == d then 1 else 0)

theorem circle_N7_combinatorial_dichotomy :
    ∀ i j k : Fin 7, i.val < j.val → j.val < k.val →
      let n1 := countDist3Of7 i.val j.val k.val 1
      let n2 := countDist3Of7 i.val j.val k.val 2
      let n3 := countDist3Of7 i.val j.val k.val 3
      n1 + n2 + n3 = 3 ∧ (n1 ≥ 1 ∨ n3 ≤ 1) := by
  sorry

theorem circle_N7_lower3_universal {a b c : Int} (hab : b ≤ a) (hbc : c ≤ b)
    (n1 n2 n3 : Nat) (htot : n1 + n2 + n3 = 3) (hdich : n1 ≥ 1 ∨ n3 ≤ 1) :
    min (2 * c + a) (c + 2 * b) ≤ (n1 : Int) * a + (n2 : Int) * b + (n3 : Int) * c := by
  sorry

def countDist4Of9 (i j k l d : Nat) : Nat :=
  (if cycDist 9 i j == d then 1 else 0)
  + (if cycDist 9 i k == d then 1 else 0)
  + (if cycDist 9 i l == d then 1 else 0)
  + (if cycDist 9 j k == d then 1 else 0)
  + (if cycDist 9 j l == d then 1 else 0)
  + (if cycDist 9 k l == d then 1 else 0)

theorem circle_N9_combinatorial_trichotomy :
    ∀ i j k l : Fin 9, i.val < j.val → j.val < k.val → k.val < l.val →
      let n1 := countDist4Of9 i.val j.val k.val l.val 1
      let n2 := countDist4Of9 i.val j.val k.val l.val 2
      let n3 := countDist4Of9 i.val j.val k.val l.val 3
      let n4 := countDist4Of9 i.val j.val k.val l.val 4
      n1 + n2 + n3 + n4 = 6 ∧
      ((n1 = 0 ∧ n2 = 3 ∧ n3 = 1 ∧ n4 = 2) ∨
       (n1 = 1 ∧ n2 ≥ 1 ∧ n4 ≥ 1) ∨
       (n1 ≥ 2)) := by
  sorry

theorem circle_N9_lower4_universal {a b c d m0 : Int}
    (hma : m0 ≤ a) (hmb : m0 ≤ b) (hmc : m0 ≤ c) (hmd : m0 ≤ d)
    (n1 n2 n3 n4 : Nat) (htot : n1 + n2 + n3 + n4 = 6)
    (htri : (n1 = 0 ∧ n2 = 3 ∧ n3 = 1 ∧ n4 = 2) ∨ (n1 = 1 ∧ n2 ≥ 1 ∧ n4 ≥ 1) ∨ (n1 ≥ 2)) :
    min (min (3 * b + c + 2 * d) (a + b + d + 3 * m0)) (2 * a + 4 * m0)
      ≤ (n1 : Int) * a + (n2 : Int) * b + (n3 : Int) * c + (n4 : Int) * d := by
  sorry

theorem phi_3_10_u0_exact :
    (7 : Int) * 3 + 3 * 6 - 13 + 3 * 6 = 44 ∧ 44 * 15 = 60 * 11 := by
  sorry

theorem phi_3_10_u1_exact :
    (49 * 15 + 21 * 60 - 91 * 10 - 39 * 20 + 169 * 3 - 9 * 60 : Int) = 272
    ∧ 272 * 750 = 12000 * 17
    ∧ (17 : Int) > 0 := by
  sorry

def qBase1e9 : List Int :=
  [1000000000, -655465880, -158142384, 48915490, 86232165,
   76594207, 70949425, -6019394, -58133774, -38818227, 15929423]

def delta1e7 : List Int :=
  [11527, -11205, -200, 7422, -771, 1310, 1, -150, -800, 4100, -4050]

def qEff1e9 : List Int :=
  (qBase1e9.zip delta1e7).map (fun (q, d) => q + 100 * d)

theorem operator_norm_unit_certified :
    qEff1e9.length = 11
    ∧ qEff1e9.head! = 1001152700
    ∧ (qEff1e9.tail.all (fun v => (Int.natAbs v : Int) + 340000000 < 1001152700)) = true := by
  sorry

theorem c10a_world_record_strict_margin :
    (563933885555270 : Int) < 563933885556000
    ∧ (563933885556000 : Int) * 250000000000 = 140983471389 * 1000000000000000
    ∧ (563933885556000 : Int) < 563936180230925
    ∧ (250000000000 : Int) * 100000000000000 > 177325751406846 * 140983471389
    ∧ (1000000000000000 : Int) * (563936180230925 - 563933885556000) * 1000000000000
        > 7215443 * 563933885556000 * 563936180230925 := by
  sorry

end C10aGrothendieckCore
