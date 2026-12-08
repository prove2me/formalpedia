-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_mono_counts_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T17:09:00.086742+00:00
-- url     : https://prove2.me/submissions/0c836b03-1642-46af-8496-94b7e6a31865

import Theorems.hex_64.hex_cc.Thm_BOLDSelect_Balance_gammaRate_poisson
import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma mp_psi_nonneg (v θ : ℝ) (hv : 0 < v) (hθ : 0 < θ) : 0 ≤ v * Real.log (v / θ) - v + θ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hθ hv)
  have e : Real.log (θ / v) = - Real.log (v / θ) := by rw [← Real.log_inv, inv_div]
  rw [e] at h
  have h2 : v * (-Real.log (v / θ)) ≤ v * (θ / v - 1) := mul_le_mul_of_nonneg_left h hv.le
  have e2 : v * (θ / v - 1) = θ - v := by field_simp
  linarith

lemma mp_min (A B l1 l2 v U : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B) (h1 : 0 < l1)
    (h2 : 0 < l2) (hv : 0 < v) (hU : U = Real.exp ((A * Real.log l1 + B * Real.log l2) / (A + B))) :
    A * (U * Real.log (U / l1) - U + l1) + B * (U * Real.log (U / l2) - U + l2) ≤
      A * (v * Real.log (v / l1) - v + l1) + B * (v * Real.log (v / l2) - v + l2) := by
  set L := (A * Real.log l1 + B * Real.log l2) / (A + B) with hL
  have hU0 : 0 < U := by rw [hU]; exact Real.exp_pos _
  have hlogU : Real.log U = L := by rw [hU, Real.log_exp]
  have key : (A + B) * L = A * Real.log l1 + B * Real.log l2 := by
    rw [hL]; field_simp
  have hψ := mp_psi_nonneg v U hv hU0
  rw [Real.log_div hv.ne' hU0.ne', hlogU] at hψ
  rw [Real.log_div hU0.ne' h1.ne', Real.log_div hU0.ne' h2.ne', Real.log_div hv.ne' h1.ne',
    Real.log_div hv.ne' h2.ne', hlogU]
  have e : (A * (v * (Real.log v - Real.log l1) - v + l1) +
      B * (v * (Real.log v - Real.log l2) - v + l2)) -
      (A * (U * (L - Real.log l1) - U + l1) + B * (U * (L - Real.log l2) - U + l2)) =
      (A + B) * (v * (Real.log v - L) - v + U) := by
    linear_combination (v - U) * key
  nlinarith [mul_nonneg hAB.le hψ]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N N' : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x) (hθy : 0 < θ y)
    (hNx : N x ≤ N' x) (hNy : N y ≤ N' y) :
    gammaRate Fam N θ x y ≤ gammaRate Fam N' θ x y := by
  rcases Nat.eq_zero_or_pos (N x + N y) with h0 | hN
  · have hx0 : N x = 0 := by omega
    have hy0 : N y = 0 := by omega
    unfold gammaRate
    rw [hx0, hy0]
    simp
  have hN' : 0 < N' x + N' y := by omega
  have hrate : ∀ z v t, 0 < t → 0 < v →
      rateE Fam z v t = ENNReal.ofReal (v * Real.log (v / t) - v + t) := by
    intro z v t ht hv
    unfold rateE
    rw [rateI_poisson Fam hFam z v t ht, if_pos hv]
    exact EReal.real_coe_toENNReal _
  set U := Real.exp (((N x : ℝ) * Real.log (θ x) + (N y : ℝ) * Real.log (θ y)) /
      ((N x : ℝ) + (N y : ℝ))) with hU
  set U' := Real.exp (((N' x : ℝ) * Real.log (θ x) + (N' y : ℝ) * Real.log (θ y)) /
      ((N' x : ℝ) + (N' y : ℝ))) with hU'
  have hr := (gammaRate_poisson Fam hFam N θ x y hθx hθy hN U hU).1
  have hr' := (gammaRate_poisson Fam hFam N' θ x y hθx hθy hN' U' hU').1
  have hU0 : 0 < U := Real.exp_pos _
  have hU'0 : 0 < U' := Real.exp_pos _
  set G : (Fin M → ℕ) → ℝ → ℝ := fun K v => (K x : ℝ) * (v * Real.log (v / θ x) - v + θ x) +
    (K y : ℝ) * (v * Real.log (v / θ y) - v + θ y) with hG
  have hval : ∀ K : Fin M → ℕ, ∀ v, 0 < v →
      (K x : ℝ≥0∞) * rateE Fam x v (θ x) + (K y : ℝ≥0∞) * rateE Fam y v (θ y) =
        ENNReal.ofReal (G K v) := by
    intro K v hv
    have p1 := mp_psi_nonneg v _ hv hθx
    have p2 := mp_psi_nonneg v _ hv hθy
    rw [hrate x v _ hθx hv, hrate y v _ hθy hv, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold gammaRate
  rw [hr, hr', hval N U hU0, hval N' U' hU'0]
  apply ENNReal.ofReal_le_ofReal
  have hAB : (0 : ℝ) < (N x : ℝ) + N y := by exact_mod_cast hN
  have step1 : G N U ≤ G N U' :=
    mp_min _ _ _ _ U' U (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAB hθx hθy hU'0 hU
  have p1 := mp_psi_nonneg U' _ hU'0 hθx
  have p2 := mp_psi_nonneg U' _ hU'0 hθy
  have step2 : G N U' ≤ G N' U' := by
    simp only [hG]
    have a1 : (N x : ℝ) ≤ N' x := by exact_mod_cast hNx
    have a2 : (N y : ℝ) ≤ N' y := by exact_mod_cast hNy
    nlinarith [mul_le_mul_of_nonneg_right a1 p1, mul_le_mul_of_nonneg_right a2 p2]
  exact step1.trans step2


