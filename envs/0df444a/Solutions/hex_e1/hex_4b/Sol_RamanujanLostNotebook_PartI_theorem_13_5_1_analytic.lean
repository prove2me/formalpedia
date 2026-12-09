-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_13_5_1_analytic
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-08T22:43:37.244138+00:00
-- url     : https://prove2.me/submissions/796cadd0-8b4b-47a2-9c90-0a1f93ad3288

import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_26.hex_77.Def_RamanujanLostNotebook_PartI_ch13_ch13Partitions
import Definitions.hex_1d.hex_04.Def_RamanujanLostNotebook_PartI_ch13_ch13Rec
import Definitions.hex_e7.hex_65.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaScaled
import Definitions.hex_b1.hex_7e.Def_RamanujanLostNotebook_PartI_ch13_ch13Y
import Definitions.hex_bb.hex_c3.Def_RamanujanLostNotebook_PartI_ch13_ch13YVec
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_06.hex_ce.Def_RNotes_Foundation_JacobiWeightedCubeBilateral
import Definitions.hex_81.hex_94.Def_RNotes_PartII_Chapter04_Entry_4_2_7
import Definitions.hex_06.hex_ce.Def_RNotes_Foundation_JacobiWeightedCubeBilateral
import Definitions.hex_81.hex_94.Def_RNotes_PartII_Chapter04_Entry_4_2_7
import Definitions.hex_bd.hex_f6.Def_RNotes_Upstream_RRThetaForms
import Mathlib
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

section

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_4_1_odd`

Title: Analytic regularized odd theta.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.4.1, p. 291.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators Topology

noncomputable section

-- The regularized exponents are natural numbers by definition.  For the
-- convergence estimate it suffices that they grow at least linearly in
-- the absolute value of the integer index, up to a fixed additive constant.
private lemma c1341_exponent_bound (a n : ℤ) (e : ℕ) :
    n.natAbs ≤ (n * n + a * n + (e : ℤ)).toNat + (a.natAbs + 1) := by
  by_cases hsmall : n.natAbs ≤ a.natAbs + 1
  · omega
  · have ha : -(a.natAbs : ℤ) ≤ a ∧ a ≤ (a.natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      exact abs_le.mp (le_rfl : |a| ≤ |a|)
    have hlarge : (a.natAbs : ℤ) + 1 ≤ (n.natAbs : ℤ) := by omega
    have he : 0 ≤ (e : ℤ) := by positivity
    have hquad : (n.natAbs : ℤ) ≤ n * n + a * n + (e : ℤ) := by
      rw [Int.natCast_natAbs n] at hlarge ⊢
      by_cases hn : 0 ≤ n
      · rw [abs_of_nonneg hn] at hlarge ⊢
        have hp : 0 ≤ n * (n + a - 1) :=
          mul_nonneg hn (by omega)
        nlinarith only [hp, he]
      · have hn' : n ≤ 0 := by omega
        rw [abs_of_nonpos hn'] at hlarge ⊢
        have hp : 0 ≤ (-n) * (-n - a - 1) :=
          mul_nonneg (by omega) (by omega)
        nlinarith only [hp, he]
    have hnon : 0 ≤ n * n + a * n + (e : ℤ) := by
      exact (Int.natCast_nonneg _).trans hquad
    have hcast :
        ((n * n + a * n + (e : ℤ)).toNat : ℤ) =
          n * n + a * n + (e : ℤ) := Int.toNat_of_nonneg hnon
    omega

-- The falling factorial is bounded by an elementary polynomial in |n|.
private lemma c1341_falling_bound (n : ℤ) (k : ℕ) :
    ‖ch13Falling n k‖ ≤ ((n.natAbs : ℝ) + (k : ℝ)) ^ k := by
  have hna : ‖(n.natAbs : ℂ)‖ = ‖(n : ℂ)‖ := norm_natAbs n
  have hn : ‖(n : ℂ)‖ = (n.natAbs : ℝ) := by
    rw [← hna, Complex.norm_natCast]
  unfold ch13Falling
  calc
    _ ≤ ∏ i ∈ Finset.range k, ‖((n - (i : ℤ) : ℤ) : ℂ)‖ :=
      Finset.norm_prod_le _ _
    _ ≤ ∏ i ∈ Finset.range k, ((n.natAbs : ℝ) + (k : ℝ)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro i hi
      have hik : (i : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (Finset.mem_range.mp hi).le
      rw [Int.cast_sub, Int.cast_natCast]
      calc
        _ ≤ ‖(n : ℂ)‖ + ‖(i : ℂ)‖ := norm_sub_le _ _
        _ = (n.natAbs : ℝ) + (i : ℝ) := by rw [hn, Complex.norm_natCast]
        _ ≤ _ := by linarith only [hik]
    _ = _ := by simp

-- Shift the standard polynomial-geometric summability theorem by k,
-- then combine its two integer half-lines.
private lemma c1341_major_summable (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (k C : ℕ) :
    Summable (fun n : ℤ =>
      ((n.natAbs : ℝ) + (k : ℝ)) ^ k * r ^ n.natAbs / r ^ C) := by
  have hrnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr]
  have hs : Summable (fun j : ℕ => (j : ℝ) ^ k * r ^ j) :=
    summable_pow_mul_geometric_of_norm_lt_one k hrnorm
  have ht : Summable (fun j : ℕ => ((j + k : ℕ) : ℝ) ^ k * r ^ (j + k)) :=
    (summable_nat_add_iff k).2 hs
  have hp : Summable (fun j : ℕ => ((j : ℝ) + (k : ℝ)) ^ k * r ^ j) := by
    refine (ht.div_const (r ^ k)).congr ?_
    intro j
    change ((j + k : ℕ) : ℝ) ^ k * r ^ (j + k) / r ^ k =
      ((j : ℝ) + (k : ℝ)) ^ k * r ^ j
    rw [Nat.cast_add, pow_add, ← mul_assoc]
    exact mul_div_cancel_right₀ _ (pow_ne_zero k hr.ne')
  have hz : Summable (fun n : ℤ =>
      ((n.natAbs : ℝ) + (k : ℝ)) ^ k * r ^ n.natAbs) := by
    apply Summable.of_nat_of_neg
    · simpa using hp
    · simpa using hp
  exact hz.div_const (r ^ C)

-- A bound uniform over the whole disk of radius r (including its center).
private lemma c1341_term_bound (a n : ℤ) (k e : ℕ) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (q : ℂ) (hq : ‖q‖ ≤ r) :
    ‖(-1 : ℂ) ^ n * ch13Falling n k * q ^ (n * n + a * n + (e : ℤ)).toNat‖ ≤
      ((n.natAbs : ℝ) + (k : ℝ)) ^ k * r ^ n.natAbs / r ^ (a.natAbs + 1) := by
  let E : ℕ := (n * n + a * n + (e : ℤ)).toNat
  let C : ℕ := a.natAbs + 1
  let A : ℝ := ((n.natAbs : ℝ) + (k : ℝ)) ^ k
  have hE : n.natAbs ≤ E + C := c1341_exponent_bound a n e
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpow : r ^ E ≤ r ^ n.natAbs / r ^ C := by
    apply (le_div_iff₀ (pow_pos hr C)).2
    rw [← pow_add]
    exact pow_le_pow_of_le_one hr.le hr1.le hE
  have hsign : ‖(-1 : ℂ) ^ n‖ = 1 := by
    simp [norm_zpow]
  change ‖(-1 : ℂ) ^ n * ch13Falling n k * q ^ E‖ ≤ A * r ^ n.natAbs / r ^ C
  rw [norm_mul, norm_mul, hsign, one_mul, norm_pow]
  calc
    _ ≤ A * r ^ E :=
      mul_le_mul (c1341_falling_bound n k)
        (pow_le_pow_left₀ (norm_nonneg q) hq E)
        (pow_nonneg (norm_nonneg q) _) hA
    _ ≤ A * (r ^ n.natAbs / r ^ C) :=
      mul_le_mul_of_nonneg_left hpow hA
    _ = _ := by ring

-- Uniformly summable holomorphic monomials on every smaller open disk.
private lemma c1341_differentiableOn (a : ℤ) (k e : ℕ) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) :
    DifferentiableOn ℂ (ch13ThetaScaled a k e) (Metric.ball 0 r) := by
  unfold ch13ThetaScaled
  apply Complex.differentiableOn_tsum_of_summable_norm
    (c1341_major_summable r hr hr1 k (a.natAbs + 1))
  · intro n
    have hd : Differentiable ℂ (fun q : ℂ =>
        (-1 : ℂ) ^ n * ch13Falling n k * q ^ (n * n + a * n + (e : ℤ)).toNat) := by
      fun_prop
    exact hd.differentiableOn
  · exact Metric.isOpen_ball
  · intro n q hq
    have hn : ‖q‖ < r := by
      simpa only [Metric.mem_ball, dist_zero_right] using hq
    exact c1341_term_bound a n k e r hr hr1 q hn.le

lemma c1341_analyticOnNhd (a : ℤ) (k e : ℕ) :
    AnalyticOnNhd ℂ (ch13ThetaScaled a k e) (Metric.ball 0 1) := by
  intro q hq
  have hq' : ‖q‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hq
  obtain ⟨r, hqr, hr1⟩ := exists_between hq'
  have hr : 0 < r := (norm_nonneg q).trans_lt hqr
  have hmem : q ∈ Metric.ball (0 : ℂ) r := by
    simpa only [Metric.mem_ball, dist_zero_right] using hqr
  exact (c1341_differentiableOn a k e r hr hr1).analyticAt
    (Metric.isOpen_ball.mem_nhds hmem)

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators Topology
theorem RamanujanLostNotebook.PartI.theorem_13_4_1_odd (m : ℤ) (k : ℕ) :
    AnalyticOnNhd ℂ (fun q : ℂ => ch13ThetaScaled (2 * m + 1) k (m * m + m).toNat q) (Metric.ball 0 1) := by
  exact c1341_analyticOnNhd (2 * m + 1) k (m * m + m).toNat

end


section

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_13_6_1_y1`

Title: Explicit recursive coefficient y1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Entry 13.6.1, p. 285, eq. (13.1.2).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators

-- In weights zero and one the partition multiplicity tuple is unique.
private theorem c1361y1_part0 :
    ch13Partitions 0 = {fun _ : Fin 0 => (0 : Fin 1)} := by
  classical
  ext t
  constructor
  · intro ht
    apply Finset.mem_singleton.mpr
    funext i
    exact Fin.elim0 i
  · intro _
    rw [ch13Partitions]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact Fin.sum_univ_zero _

private theorem c1361y1_part1 :
    ch13Partitions 1 = {fun _ : Fin 1 => (1 : Fin 2)} := by
  classical
  ext t
  constructor
  · intro ht
    rw [ch13Partitions] at ht
    have hv : (t 0).val = 1 := by
      simpa only [Fin.sum_univ_one, Fin.val_zero, zero_add, one_mul] using
        (Finset.mem_filter.mp ht).2
    apply Finset.mem_singleton.mpr
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply Fin.ext
    simpa using hv
  · intro ht
    rw [Finset.mem_singleton] at ht
    subst t
    norm_num [ch13Partitions, Fin.sum_univ_one]

-- The j=1 summand is zero because the preceding coefficient vector is zero.
private theorem c1361y1_rec (z : ℂ) :
    ch13Rec z (fun _ => 0) 1 = -(ch13ThetaScaled 2 0 1 z) / (1-z) := by
  classical
  norm_num [ch13Rec, Finset.sum_range_succ, c1361y1_part0, c1361y1_part1,
    Fin.sum_univ_zero, Fin.sum_univ_one, Fin.prod_univ_zero, Fin.prod_univ_one,
    qPoch, Finset.prod_range_succ, Nat.factorial] <;> ring

private theorem c1361y1_psi (z : ℂ) :
    thetaPsi z = RNotes.PartII.Chapter01.Entry_1_6_6.psi z := by
  unfold thetaPsi RNotes.PartII.Chapter01.Entry_1_6_6.psi
    RNotes.PartII.Chapter01.Entry_1_6_6.psiTerm
  apply tsum_congr
  intro n
  have ht := RNotesQseries.two_mul_triangular n
  have he : n * (n+1) / 2 = RNotesQseries.triangular n := by omega
  rw [he]

-- The integer exponent in theta_(1,1) is twice the forward triangular
-- exponent, even on the negative half-line.
theorem c1361y1_weighted (z : ℂ) (hz2 : ‖z^2‖ < 1) :
    ch13ThetaScaled 1 1 0 z = RNotes.eulerFunction (z^2)^3 := by
  rw [RNotes.JacobiWeightedCube.eulerFunction_cube_bilateral (z^2) hz2]
  unfold ch13ThetaScaled
  apply tsum_congr
  intro n
  have ht : (2 : ℤ) * (RNotes.thetaForwardExponent n : ℤ) = n * (n+1) := by
    rw [RNotes.thetaForwardExponent_cast, RNotes.thetaForwardInteger, mul_comm]
    exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)
  have he : (n*n+1*n+(0:ℤ)).toNat = 2 * RNotes.thetaForwardExponent n := by
    have he' : n*n+1*n+(0:ℤ) = ((2 * RNotes.thetaForwardExponent n : ℕ) : ℤ) := by
      push_cast
      nlinarith only [ht]
    exact (congrArg Int.toNat he').trans (Int.toNat_natCast _)
  have hf : ch13Falling n 1 = (n:ℂ) := by
    simp [ch13Falling]
  change (-1:ℂ)^n * ch13Falling n 1 * z^(n*n+1*n+(0:ℤ)).toNat =
    RNotes.JacobiWeightedCube.weightedTerm (z^2) n
  rw [hf, he, pow_mul, RNotes.JacobiWeightedCube.weightedTerm, Int.cast_negOnePow]

-- The regularizing exponent makes the numerator exactly the negative
-- of f(-z,-z), by the bijective integer shift n ↦ n+1.
private theorem c1361y1_numerator (z : ℂ) (hz0 : z ≠ 0) :
    ch13ThetaScaled 2 0 1 z = -RNotes.ramanujanTheta (-z) (-z) := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun n => n+1
      invFun := fun n => n-1
      left_inv := by
        intro n
        change (n + 1) - 1 = n
        omega
      right_inv := by
        intro n
        change (n - 1) + 1 = n
        omega }
  have hr : z^2 = (-z)*(-z) := by ring
  have hd : -z/z = (-1:ℂ) := by field_simp [hz0]
  unfold ch13ThetaScaled RNotes.ramanujanTheta
  calc
    _ = ∑' n : ℤ, -RNotes.ramanujanThetaTerm (-z) (-z) (e n) := by
      apply tsum_congr
      intro n
      have hterm := RNotes.thetaTerm_eq_jacobiTerm_of_sq
        (-z) (-z) z (neg_ne_zero.mpr hz0) (neg_ne_zero.mpr hz0) hr (e n)
      rw [hd] at hterm
      rw [hterm]
      change (-1:ℂ)^n * ch13Falling n 0 * z^(n*n+2*n+(1:ℤ)).toNat =
        -((-1:ℂ)^(n+1) * z^((n+1)^2 : ℤ))
      have he : (n*n+2*n+(1:ℤ)).toNat = ((n+1)^2 : ℤ).toNat := by
        congr 1
        ring
      have hp : z^((n+1)^2 : ℤ).toNat = z^((n+1)^2 : ℤ) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (sq_nonneg (n+1))]
      rw [show ch13Falling n 0 = 1 by simp [ch13Falling], mul_one, he, hp,
        zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0) n 1, zpow_one]
      ring
    _ = _ := by
      rw [tsum_neg, e.tsum_eq]

private theorem c1361y1_main (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    thetaPsi z ≠ 0 ∧
    ch13Y z 1 = 1 / ((1-z) * thetaPsi z^2) := by
  have hz2 : ‖z^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
  let E : ℂ := RNotes.qPochhammerInfinity (z^2) (z^2)
  let O : ℂ := RNotes.qPochhammerInfinity z (z^2)
  have hE : E ≠ 0 := RNotes.eulerPochhammerInfinity_ne_zero (z^2) hz2
  have hO : O ≠ 0 := RNotes.PartII.Chapter04.Entry_4_2_7.oddProduct_ne_zero z hz
  have h1 : 1-z ≠ 0 := by
    intro h
    have h' : z = 1 := (sub_eq_zero.mp h).symm
    rw [h', norm_one] at hz
    exact (lt_irrefl (1:ℝ)) hz
  have hpsi : thetaPsi z = E/O := by
    rw [c1361y1_psi]
    exact (RNotes.PartII.Chapter04.Entry_4_2_7.specializedProductQuotient_eq_psi z hz).symm
  have htheta : RNotes.ramanujanTheta (-z) (-z) = O*O*E := by
    have hm : (-z)*(-z) = z^2 := by ring
    have hb : ‖(-z)*(-z)‖ < 1 := by rwa [hm]
    rw [RNotes.ramanujanTheta_eq_thetaProduct (-z) (-z)
      (neg_ne_zero.mpr hz0) (neg_ne_zero.mpr hz0) hb]
    unfold RNotes.ramanujanThetaProduct
    rw [neg_neg, hm]
  constructor
  · rw [hpsi]
    exact div_ne_zero hE hO
  · have hy : ch13Y z 1 =
        ch13Rec z (fun _ => 0) 1 / ch13ThetaScaled 1 1 0 z := by
      simp [ch13Y, ch13YVec]
    rw [hy, c1361y1_rec, c1361y1_numerator z hz0, htheta,
      c1361y1_weighted z hz2, neg_neg, hpsi]
    change ((O*O*E)/(1-z))/E^3 = 1/((1-z)*(E/O)^2)
    field_simp [hE, hO, h1] <;> ring

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
theorem RamanujanLostNotebook.PartI.entry_13_6_1_y1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    thetaPsi (q : ℂ) ≠ 0 ∧
    ch13Y (q : ℂ) 1 = 1 / ((1 - (q : ℂ)) * thetaPsi (q : ℂ) ^ 2) := by
  have hqC0 : (q : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hq0)
  have hqC : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    linarith
  exact c1361y1_main (q : ℂ) hqC0 hqC

end


set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_5_1_analytic`

Title: Analyticity of each recursive coefficient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.5.1, p. 291.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators Topology

noncomputable section

-- The theta series `theta_(1,1)` is the cube of the Euler function, hence
-- nonzero on the open unit disk.
private lemma ch13Theta_one_one_zero_ne (q : ℂ) (hq : ‖q‖ < 1) :
    ch13ThetaScaled 1 1 0 q ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [c1361y1_weighted q hq2]
  exact pow_ne_zero 3 (RNotes.Upstream.eulerFunction_ne_zero (q ^ 2) hq2)

-- The finite q-Pochhammer symbol `(q; q)_n` is nonzero on the open unit disk.
private lemma qPoch_self_ne (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPoch q q n ≠ 0 := by
  unfold qPoch
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  have h : q * q ^ k = q ^ (k + 1) := by rw [pow_succ']
  rw [h]
  apply sub_ne_zero.mpr
  intro hzero
  have hlt : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  rw [← hzero] at hlt
  simp at hlt

-- The recursion numerator is analytic in `q` whenever the coefficient vector is.
private lemma ch13Rec_analytic (y : ℕ → ℂ → ℂ) (N : ℕ)
    (hy : ∀ j, AnalyticOnNhd ℂ (y j) (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (fun q => ch13Rec q (fun j => y j q) N) (Metric.ball 0 1) := by
  unfold ch13Rec
  have h₁ : (fun q => ∑ j ∈ Finset.range (N + 1),
      ∑ t ∈ ch13Partitions j,
        (-1 : ℂ) ^ (N - j + ∑ i : Fin j, (t i).val) *
          (∏ i : Fin j, y (i.val + 1) q ^ (t i).val) *
          ch13ThetaScaled ((N - j + 1 : ℕ) : ℤ) (∑ i : Fin j, (t i).val)
            ((N - j) * (N - j + 1) / 2) q /
          (qPoch q q (N - j) * ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ))) =
      (∑ j ∈ Finset.range (N + 1), fun q =>
        ∑ t ∈ ch13Partitions j,
          (-1 : ℂ) ^ (N - j + ∑ i : Fin j, (t i).val) *
            (∏ i : Fin j, y (i.val + 1) q ^ (t i).val) *
            ch13ThetaScaled ((N - j + 1 : ℕ) : ℤ) (∑ i : Fin j, (t i).val)
              ((N - j) * (N - j + 1) / 2) q /
            (qPoch q q (N - j) * ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ))) := by
    funext q
    simp only [Finset.sum_apply]
  rw [h₁]
  apply Finset.analyticOnNhd_sum
  intro j hj
  have h₂ : (fun q => ∑ t ∈ ch13Partitions j,
      (-1 : ℂ) ^ (N - j + ∑ i : Fin j, (t i).val) *
        (∏ i : Fin j, y (i.val + 1) q ^ (t i).val) *
        ch13ThetaScaled ((N - j + 1 : ℕ) : ℤ) (∑ i : Fin j, (t i).val)
          ((N - j) * (N - j + 1) / 2) q /
        (qPoch q q (N - j) * ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ))) =
      (∑ t ∈ ch13Partitions j, fun q =>
        (-1 : ℂ) ^ (N - j + ∑ i : Fin j, (t i).val) *
          (∏ i : Fin j, y (i.val + 1) q ^ (t i).val) *
          ch13ThetaScaled ((N - j + 1 : ℕ) : ℤ) (∑ i : Fin j, (t i).val)
            ((N - j) * (N - j + 1) / 2) q /
          (qPoch q q (N - j) * ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ))) := by
    funext q
    simp only [Finset.sum_apply]
  rw [h₂]
  apply Finset.analyticOnNhd_sum
  intro t ht
  have hf₁ : AnalyticOnNhd ℂ
      (fun q => ∏ i : Fin j, y (i.val + 1) q ^ (t i).val) (Metric.ball 0 1) := by
    apply Finset.analyticOnNhd_fun_prod
    intro i hi
    exact (hy (i.val + 1)).pow (t i).val
  have hf₂ : AnalyticOnNhd ℂ
      (fun q => ch13ThetaScaled ((N - j + 1 : ℕ) : ℤ) (∑ i : Fin j, (t i).val)
        ((N - j) * (N - j + 1) / 2) q) (Metric.ball 0 1) :=
    c1341_analyticOnNhd _ _ _
  have hf₃ : AnalyticOnNhd ℂ (fun q : ℂ => qPoch q q (N - j)) (Metric.ball 0 1) := by
    unfold qPoch
    apply Finset.analyticOnNhd_fun_prod
    intro k hk
    have h : (fun q : ℂ => 1 - q * q ^ k) = (fun q : ℂ => 1 - q ^ (k + 1)) := by
      funext q
      rw [pow_succ]
      ring
    rw [h]
    exact analyticOnNhd_const.sub (analyticOnNhd_id.pow (k + 1))
  have hconst₁ : AnalyticOnNhd ℂ
      (fun _ : ℂ => (-1 : ℂ) ^ (N - j + ∑ i : Fin j, (t i).val)) (Metric.ball 0 1) :=
    analyticOnNhd_const
  have hconst₂ : AnalyticOnNhd ℂ
      (fun _ : ℂ => ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ)) (Metric.ball 0 1) :=
    analyticOnNhd_const
  have hnum : AnalyticOnNhd ℂ
      (fun q => (-1 : ℂ) ^ (N - j + ∑ i : Fin j, (t i).val) *
        (∏ i : Fin j, y (i.val + 1) q ^ (t i).val) *
        ch13ThetaScaled ((N - j + 1 : ℕ) : ℤ) (∑ i : Fin j, (t i).val)
          ((N - j) * (N - j + 1) / 2) q) (Metric.ball 0 1) :=
    (hconst₁.mul hf₁).mul hf₂
  have hden : AnalyticOnNhd ℂ
      (fun q => qPoch q q (N - j) * ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ))
      (Metric.ball 0 1) :=
    hf₃.mul hconst₂
  have hden_ne : ∀ q ∈ Metric.ball 0 1,
      qPoch q q (N - j) * ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ) ≠ 0 := by
    intro q hq
    apply mul_ne_zero
    · exact qPoch_self_ne q (by simpa [Metric.mem_ball, dist_zero_right] using hq) (N - j)
    · apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      exact_mod_cast Nat.factorial_ne_zero (t i).val
  exact hnum.div hden hden_ne

-- The triangular recursion preserves analyticity, coefficient by coefficient.
private lemma ch13YVec_analytic (M : ℕ) :
    ∀ i, AnalyticOnNhd ℂ (fun q => ch13YVec q M i) (Metric.ball 0 1) := by
  induction M with
  | zero =>
      intro i
      simp only [ch13YVec]
      exact analyticOnNhd_const
  | succ M ih =>
      intro i
      by_cases hi : i = M + 1
      · subst i
        simp only [ch13YVec, if_true]
        apply AnalyticOnNhd.div
        · exact ch13Rec_analytic (fun j q => ch13YVec q M j) (M + 1) ih
        · exact c1341_analyticOnNhd 1 1 0
        · intro q hq
          exact ch13Theta_one_one_zero_ne q
            (by simpa [Metric.mem_ball, dist_zero_right] using hq)
      · simp only [ch13YVec, hi, if_false]
        exact ih i

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators Topology
theorem solution (i : ℕ) (hi : 0 < i) :
    AnalyticOnNhd ℂ (fun q : ℂ => ch13Y q i) (Metric.ball 0 1) := by
  simpa [ch13Y] using ch13YVec_analytic i i
