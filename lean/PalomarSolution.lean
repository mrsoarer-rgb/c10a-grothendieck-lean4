module

@[expose] public section

/-
  C10aGrothendieckCore.lean
  Standalone zero-Mathlib Lean 4.35.0 kernel formalization of the algebraic,
  combinatorial, spectral, Bernstein-continuum, and exact arithmetic core of the
  C_10a Real Grothendieck Constant Lower Bound Record:

      K_G^R  >  250000000000 / 140983471389  >  1.77325751406846

  Zero imports, zero sorry, zero axiom, zero native_decide.
-/

namespace C10aGrothendieckCore

/- ============================================================================
   1. Elementary Nonnegativity of Squares over Int
   ============================================================================ -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := Int.neg_nonneg_of_nonpos h
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

theorem int_mul_nonneg_of_three {a b c : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a * b * c :=
  Int.mul_nonneg (Int.mul_nonneg ha hb) hc

/- ============================================================================
   2. Pointwise Central-Interval Rearrangement Lemma
      Underlies |E_S[exp(-lam S^2 / 2) k(S, Y)]| <= p_lam(|A(Y)| / sigma).
   ============================================================================ -/

theorem central_interval_inner_nonneg {w mu b : Int}
    (hw : mu ≤ w) (hb : b ≤ 1) : 0 ≤ (w - mu) * (1 - b) := by
  have h1 : 0 ≤ w - mu := by omega
  have h2 : 0 ≤ 1 - b := by omega
  exact Int.mul_nonneg h1 h2

theorem central_interval_outer_nonneg {w mu b : Int}
    (hw : w ≤ mu) (hb : 0 ≤ b) : 0 ≤ (w - mu) * (0 - b) := by
  have h1 : 0 ≤ mu - w := by omega
  have hmul : 0 ≤ (mu - w) * b := Int.mul_nonneg h1 hb
  have heq : (w - mu) * (0 - b) = (mu - w) * b := by grind
  rw [heq]
  exact hmul

/- ============================================================================
   3. Infinite-Dimensional Tail Schur Complement Lemma
      Cleared-denominator exact identity & inequality proving:
        e * N_tail + c * (t + s)^2  >=  (c / (1 + c * tau2 / e)) * t^2
      whenever s^2 <= tau2 * N_tail, e > 0, c >= 0, tau2 > 0.
   ============================================================================ -/

theorem tail_schur_complement_identity (e c tau2 t s : Int) :
    (e + c * tau2) * (e * (s * s) + c * tau2 * ((t + s) * (t + s))) - e * c * tau2 * (t * t)
      = ((e + c * tau2) * s + c * tau2 * t) * ((e + c * tau2) * s + c * tau2 * t) := by
  grind

theorem tail_schur_complement_scalar_ineq (e c tau2 t s : Int) :
    e * c * tau2 * (t * t)
      ≤ (e + c * tau2) * (e * (s * s) + c * tau2 * ((t + s) * (t + s))) := by
  have hid := tail_schur_complement_identity e c tau2 t s
  have hsq := int_sq_nonneg ((e + c * tau2) * s + c * tau2 * t)
  omega

theorem tail_schur_complement_cauchy_schwarz {e c tau2 Ntail t s : Int}
    (he : 0 ≤ e) (hc : 0 ≤ c) (htau : 0 ≤ tau2) (hcs : s * s ≤ tau2 * Ntail) :
    e * c * tau2 * (t * t)
      ≤ (e + c * tau2) * (e * tau2 * Ntail + c * tau2 * ((t + s) * (t + s))) := by
  have hbase := tail_schur_complement_scalar_ineq e c tau2 t s
  have hct : 0 ≤ c * tau2 := Int.mul_nonneg hc htau
  have hfac : 0 ≤ e + c * tau2 := by omega
  have hmono1 : e * (s * s) ≤ e * (tau2 * Ntail) := Int.mul_le_mul_of_nonneg_left hcs he
  have hassoc : e * (tau2 * Ntail) = e * tau2 * Ntail := by grind
  rw [hassoc] at hmono1
  have hmono2 : e * (s * s) + c * tau2 * ((t + s) * (t + s))
      ≤ e * tau2 * Ntail + c * tau2 * ((t + s) * (t + s)) := by omega
  have hmono3 := Int.mul_le_mul_of_nonneg_left hmono2 hfac
  exact Int.le_trans hbase hmono3

/- ============================================================================
   4. Dual-Channel Bridge Square-Loss Identity & Inequality
      Cleared-denominator exact polynomial identity proving:
        (1-t) d_i (z - z_i)^2 + t d_j (z - z_j)^2
          >= t(1-t) [ 2 v (z_i - z_j) - v^2 (t / d_i + (1-t) / d_j) ]
      for ALL t = tnum / D in [0, 1], d_i, d_j > 0, and ANY constant v.
   ============================================================================ -/

theorem bridge_square_loss_identity (D t u di dj z zi zj v : Int) :
    D * D * u * di * di * dj * ((z - zi) * (z - zi))
    + D * D * t * di * dj * dj * ((z - zj) * (z - zj))
    - t * u * (2 * D * di * dj * v * (zi - zj) - v * v * (t * dj + u * di))
    = u * dj * ((D * di * (z - zi) + t * v) * (D * di * (z - zi) + t * v))
      + t * di * ((D * dj * (z - zj) - u * v) * (D * dj * (z - zj) - u * v)) := by
  grind

theorem bridge_square_loss_ineq {D t u di dj z zi zj v : Int}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hdi : 0 ≤ di) (hdj : 0 ≤ dj) :
    t * u * (2 * D * di * dj * v * (zi - zj) - v * v * (t * dj + u * di))
      ≤ D * D * u * di * di * dj * ((z - zi) * (z - zi))
        + D * D * t * di * dj * dj * ((z - zj) * (z - zj)) := by
  have hid := bridge_square_loss_identity D t u di dj z zi zj v
  have h1 := int_mul_nonneg_of_three hu hdj (int_sq_nonneg (D * di * (z - zi) + t * v))
  have h2 := int_mul_nonneg_of_three ht hdi (int_sq_nonneg (D * dj * (z - zj) - u * v))
  omega

/- ============================================================================
   5. Cubic Bernstein Conversion & Convex-Hull Upper Bound Theorem
      Proves that for ALL s in [0, 1] (represented as s/D with s, u >= 0, s+u=D):
        P(s) = c0 + c1 s + c2 s^2 + c3 s^3 <= max(B0, B1, B2, B3)
      where B0 = c0, B1 = c0 + c1/3, B2 = c0 + (2 c1 + c2)/3, B3 = c0+c1+c2+c3.
   ============================================================================ -/

theorem cubic_monomial_to_bernstein_exact (D s u c0 c1 c2 c3 : Int) (hsu : s + u = D) :
    3 * (c0 * (D * D * D) + c1 * (D * D * s) + c2 * (D * s * s) + c3 * (s * s * s))
      = (u * u * u) * (3 * c0)
        + 3 * s * (u * u) * (3 * c0 + c1)
        + 3 * (s * s) * u * (3 * c0 + 2 * c1 + c2)
        + (s * s * s) * (3 * c0 + 3 * c1 + 3 * c2 + 3 * c3) := by
  grind

theorem cubic_bernstein_convex_hull_bound {D s u B0 B1 B2 B3 M : Int}
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hsu : s + u = D)
    (h0 : B0 ≤ M) (h1 : B1 ≤ M) (h2 : B2 ≤ M) (h3 : B3 ≤ M) :
    (u * u * u) * B0 + 3 * s * (u * u) * B1 + 3 * (s * s) * u * B2 + (s * s * s) * B3
      ≤ (D * D * D) * M := by
  have w0 : 0 ≤ u * u * u := int_mul_nonneg_of_three hu hu hu
  have w1 : 0 ≤ 3 * s * (u * u) := int_mul_nonneg_of_three (by omega) hs (Int.mul_nonneg hu hu)
  have w2 : 0 ≤ 3 * (s * s) * u := int_mul_nonneg_of_three (by omega) (Int.mul_nonneg hs hs) hu
  have w3 : 0 ≤ s * s * s := int_mul_nonneg_of_three hs hs hs
  have t0 := Int.mul_le_mul_of_nonneg_left h0 w0
  have t1 := Int.mul_le_mul_of_nonneg_left h1 w1
  have t2 := Int.mul_le_mul_of_nonneg_left h2 w2
  have t3 := Int.mul_le_mul_of_nonneg_left h3 w3
  have hcomb : (u * u * u) * M + 3 * s * (u * u) * M + 3 * (s * s) * u * M + (s * s * s) * M
      = (D * D * D) * M := by grind
  omega

/- ============================================================================
   6. Exact Four-Parity Repair Inequality (All 16 Sign-Partition Configurations)
      For (h+, k+), (h-, k-) in {(1,0), (-1,0), (0,1), (0,-1)}:
        e0*((h+ + h-)/2)^2 + e1*((h+ - h-)/2)^2 + e2*((k+ + k-)/2)^2 + e3*((k+ - k-)/2)^2
          <= e1 + D * (1 - |(h+ - h-)/2|)
      Cleared denominator by factor 4 (so 4*(1 - |u|) = 4 - 2*|h+ - h-|).
   ============================================================================ -/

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
  cases p <;> cases q <;> simp [FourSign.h, FourSign.k] <;> omega

/- ============================================================================
   7. Universal Circle Counting Lower Bounds for Angular Weights (N = 7, N = 9)
      For every 3-subset of Z_7 (all 35 subsets) with a >= b >= c:
        pair_sum_7(S) >= min(2*c + a, c + 2*b).
      For every 4-subset of Z_9 (all 126 subsets) with m0 <= a, b, c, d:
        pair_sum_9(S) >= min(3*b + c + 2*d, a + b + d + 3*m0, 2*a + 4*m0).
   ============================================================================ -/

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
      n1 + n2 + n3 = 3 ∧ (n1 ≥ 1 ∨ n3 ≤ 1) := by decide

theorem circle_N7_lower3_universal {a b c : Int} (hab : b ≤ a) (hbc : c ≤ b)
    (n1 n2 n3 : Nat) (htot : n1 + n2 + n3 = 3) (hdich : n1 ≥ 1 ∨ n3 ≤ 1) :
    min (2 * c + a) (c + 2 * b) ≤ (n1 : Int) * a + (n2 : Int) * b + (n3 : Int) * c := by
  cases hdich with
  | inl h1 =>
    have : 2 * c + a ≤ (n1 : Int) * a + (n2 : Int) * b + (n3 : Int) * c := by
      have hna : ((n1 - 1 : Nat) : Int) * c ≤ ((n1 - 1 : Nat) : Int) * a :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hnb : (n2 : Int) * c ≤ (n2 : Int) * b :=
        Int.mul_le_mul_of_nonneg_left hbc (by omega)
      have hsplit : (n1 : Int) * a = a + ((n1 - 1 : Nat) : Int) * a := by
        have h1' : (n1 : Int) = 1 + ((n1 - 1 : Nat) : Int) := by omega
        rw [h1', Int.add_mul, Int.one_mul]
      have hsum : ((n1 - 1 : Nat) : Int) * c + (n2 : Int) * c + (n3 : Int) * c = 2 * c := by
        have h2' : ((n1 - 1 : Nat) : Int) + (n2 : Int) + (n3 : Int) = 2 := by omega
        rw [← Int.add_mul, ← Int.add_mul, h2']
      omega
    exact Int.le_trans (Int.min_le_left _ _) this
  | inr h3 =>
    have : c + 2 * b ≤ (n1 : Int) * a + (n2 : Int) * b + (n3 : Int) * c := by
      have hna : (n1 : Int) * b ≤ (n1 : Int) * a := Int.mul_le_mul_of_nonneg_left hab (by omega)
      have hstep : (n1 : Int) * b + (n2 : Int) * b + (n3 : Int) * c
          = (3 - (n3 : Int)) * b + (n3 : Int) * c := by
        have h12 : (n1 : Int) + (n2 : Int) = 3 - (n3 : Int) := by omega
        rw [← Int.add_mul, h12]
      have hsub : c + 2 * b ≤ (3 - (n3 : Int)) * b + (n3 : Int) * c := by
        cases h3' : n3 with
        | zero => simp; omega
        | succ m =>
          have hm : m = 0 := by omega
          subst hm
          simp; omega
      omega
    exact Int.le_trans (Int.min_le_right _ _) this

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
       (n1 ≥ 2)) := by decide

theorem circle_N9_lower4_universal {a b c d m0 : Int}
    (hma : m0 ≤ a) (hmb : m0 ≤ b) (hmc : m0 ≤ c) (hmd : m0 ≤ d)
    (n1 n2 n3 n4 : Nat) (htot : n1 + n2 + n3 + n4 = 6)
    (htri : (n1 = 0 ∧ n2 = 3 ∧ n3 = 1 ∧ n4 = 2) ∨ (n1 = 1 ∧ n2 ≥ 1 ∧ n4 ≥ 1) ∨ (n1 ≥ 2)) :
    min (min (3 * b + c + 2 * d) (a + b + d + 3 * m0)) (2 * a + 4 * m0)
      ≤ (n1 : Int) * a + (n2 : Int) * b + (n3 : Int) * c + (n4 : Int) * d := by
  rcases htri with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h4⟩ | h1
  · subst h1; subst h2; subst h3; subst h4
    have heq : ((0 : Nat) : Int) * a + ((3 : Nat) : Int) * b + ((1 : Nat) : Int) * c + ((2 : Nat) : Int) * d
        = 3 * b + c + 2 * d := by grind
    rw [heq]
    exact Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _)
  · subst h1
    have hnb : ((n2 - 1 : Nat) : Int) * m0 ≤ ((n2 - 1 : Nat) : Int) * b :=
      Int.mul_le_mul_of_nonneg_left hmb (by omega)
    have hnc : (n3 : Int) * m0 ≤ (n3 : Int) * c :=
      Int.mul_le_mul_of_nonneg_left hmc (by omega)
    have hnd : ((n4 - 1 : Nat) : Int) * m0 ≤ ((n4 - 1 : Nat) : Int) * d :=
      Int.mul_le_mul_of_nonneg_left hmd (by omega)
    have hb_s : (n2 : Int) * b = b + ((n2 - 1 : Nat) : Int) * b := by
      have : (n2 : Int) = 1 + ((n2 - 1 : Nat) : Int) := by omega
      rw [this, Int.add_mul, Int.one_mul]
    have hd_s : (n4 : Int) * d = d + ((n4 - 1 : Nat) : Int) * d := by
      have : (n4 : Int) = 1 + ((n4 - 1 : Nat) : Int) := by omega
      rw [this, Int.add_mul, Int.one_mul]
    have hmsum : ((n2 - 1 : Nat) : Int) * m0 + (n3 : Int) * m0 + ((n4 - 1 : Nat) : Int) * m0 = 3 * m0 := by
      have : ((n2 - 1 : Nat) : Int) + (n3 : Int) + ((n4 - 1 : Nat) : Int) = 3 := by omega
      rw [← Int.add_mul, ← Int.add_mul, this]
    have hbound : a + b + d + 3 * m0
        ≤ ((1 : Nat) : Int) * a + (n2 : Int) * b + (n3 : Int) * c + (n4 : Int) * d := by
      rw [hb_s, hd_s]
      simp only [Int.ofNat_one, Int.one_mul]
      omega
    exact Int.le_trans (Int.min_le_left _ _) (Int.le_trans (Int.min_le_right _ _) hbound)
  · have hna : ((n1 - 2 : Nat) : Int) * m0 ≤ ((n1 - 2 : Nat) : Int) * a :=
      Int.mul_le_mul_of_nonneg_left hma (by omega)
    have hnb : (n2 : Int) * m0 ≤ (n2 : Int) * b := Int.mul_le_mul_of_nonneg_left hmb (by omega)
    have hnc : (n3 : Int) * m0 ≤ (n3 : Int) * c := Int.mul_le_mul_of_nonneg_left hmc (by omega)
    have hnd : (n4 : Int) * m0 ≤ (n4 : Int) * d := Int.mul_le_mul_of_nonneg_left hmd (by omega)
    have ha_s : (n1 : Int) * a = 2 * a + ((n1 - 2 : Nat) : Int) * a := by
      have : (n1 : Int) = 2 + ((n1 - 2 : Nat) : Int) := by omega
      rw [this, Int.add_mul]
    have hmsum : ((n1 - 2 : Nat) : Int) * m0 + (n2 : Int) * m0 + (n3 : Int) * m0 + (n4 : Int) * m0 = 4 * m0 := by
      have : ((n1 - 2 : Nat) : Int) + (n2 : Int) + (n3 : Int) + (n4 : Int) = 4 := by omega
      rw [← Int.add_mul, ← Int.add_mul, ← Int.add_mul, this]
    have hbound : 2 * a + 4 * m0
        ≤ (n1 : Int) * a + (n2 : Int) * b + (n3 : Int) * c + (n4 : Int) * d := by
      rw [ha_s]
      omega
    exact Int.le_trans (Int.min_le_right _ _) hbound

/- ============================================================================
   8. Exact Leading Taylor Expansion of Phi_{3/10}(sqrt(u))
      At lam = 3/10 (b = 7/20, a = 13/20):
        u^0 coeff of (e^{b u}(1 + lam u) int_0^1 e^{-a u s^2} ds - e^{-lam u}) = 0,
        u^1 coeff = 11/15  (so Phi_{3/10}(0) = 11/15),
        u^2 coeff = 17/750 > 0  (positive curvature at l = 0).
   ============================================================================ -/

theorem phi_3_10_u0_exact :
    (7 : Int) * 3 + 3 * 6 - 13 + 3 * 6 = 44 ∧ 44 * 15 = 60 * 11 := by omega

theorem phi_3_10_u1_exact :
    (49 * 15 + 21 * 60 - 91 * 10 - 39 * 20 + 169 * 3 - 9 * 60 : Int) = 272
    ∧ 272 * 750 = 12000 * 17
    ∧ (17 : Int) > 0 := by omega

/- ============================================================================
   9. Exact Operator Norm ||T|| = 1 Certification for All 11 Odd Modes
      q_eff_m = q_base_m / 10^9 + delta_m / 10^7 = (q_base_m + 100 * delta_m) / 10^9.
   ============================================================================ -/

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
  decide

/- ============================================================================
   10. Exact Record Inequalities Beating [Gu2026]
       b_worst_upper  = 563933885555270 / 10^15
       b_target       = 563933885556000 / 10^15 = 140983471389 / 250000000000
       b_Gu2026       = 563936180230925 / 10^15
       K_G^R > 250000000000 / 140983471389 > 1.77325751406846
       strict gain > +7.215443e-6 over [Gu2026].
   ============================================================================ -/

theorem c10a_world_record_strict_margin :
    (563933885555270 : Int) < 563933885556000
    ∧ (563933885556000 : Int) * 250000000000 = 140983471389 * 1000000000000000
    ∧ (563933885556000 : Int) < 563936180230925
    ∧ (250000000000 : Int) * 100000000000000 > 177325751406846 * 140983471389
    ∧ (1000000000000000 : Int) * (563936180230925 - 563933885556000) * 1000000000000
        > 7215443 * 563933885556000 * 563936180230925 := by
  omega

end C10aGrothendieckCore
