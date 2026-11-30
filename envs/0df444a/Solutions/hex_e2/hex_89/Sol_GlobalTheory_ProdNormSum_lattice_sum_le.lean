-- Prove2me | solution 1 for GlobalTheory.ProdNormSum.lattice_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:04:31.519446+00:00
-- url     : https://prove2.me/submissions/0c4e1bc8-349f-4178-818e-e66fa5267897

import Mathlib
import Definitions.hex_6d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeSumProdNormLeOfProdNormLowerBound
import Theorems.hex_c8.hex_b2.Thm_GlobalTheory_ProdNormSum_const_le_exp
import Theorems.hex_ef.hex_ee.Thm_GlobalTheory_ProdNormSum_sum_prod_inv_one_add_norm_pow_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Set Finset Filter Topology
open GlobalTheory GlobalTheory.ProdNormSum
namespace GlobalTheory.ProdNormSum
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [Nonempty ι] (n : ℕ)
    (Λ : AddSubgroup (ι → EuclideanSpace ℂ (Fin n))) (R : ℝ), 1 ≤ n → 1 < R →
    (∀ w ∈ Λ, w ≠ 0 → R ≤ ∏ τ, ‖w τ‖) → ∀ s : Finset (ι → EuclideanSpace ℂ (Fin n)),
    (∀ w ∈ s, w ∈ Λ ∧ w ≠ 0) →
    ∑ w ∈ s, ∏ τ, (((1 + ‖w τ‖) / 3) ^ (2 * n + 5))⁻¹ ≤
      Real.exp ((6 * n + 9) * Fintype.card ι) / R := by
  intro ι _ _ n Λ R hn hR hΛ s hs
  classical
  have hR0 : 0 < R := by linarith

  have hsep : ∀ w ∈ s, ∀ w' ∈ s, w ≠ w' → ∃ τ, 1 ≤ ‖w τ - w' τ‖ := by
    intro w hw w' hw' hne
    by_contra hcon
    push_neg at hcon
    have hmem : w - w' ∈ Λ := Λ.sub_mem (hs w hw).1 (hs w' hw').1
    have hne0 : w - w' ≠ 0 := sub_ne_zero.2 hne
    have h1 := hΛ _ hmem hne0
    have h2 : ∏ τ, ‖(w - w') τ‖ ≤ 1 :=
      Finset.prod_le_one (fun τ _ => norm_nonneg _) fun τ _ => (hcon τ).le
    linarith
  have hP := sum_prod_inv_one_add_norm_pow_le ι n hn s hsep
  set d := Fintype.card ι with hd
  set K : ℝ := (3 : ℝ) ^ (2 * n + 5) with hK

  have hterm : ∀ w ∈ s, ∏ τ, (((1 + ‖w τ‖) / 3) ^ (2 * n + 5))⁻¹ ≤
      K ^ d * (∏ τ, ((1 + ‖w τ‖) ^ (2 * n + 4))⁻¹) * R⁻¹ := by
    intro w hw
    have hx : ∀ τ, 0 < 1 + ‖w τ‖ := fun τ => by positivity
    have e : ∀ τ, (((1 + ‖w τ‖) / 3) ^ (2 * n + 5))⁻¹ =
        K * ((1 + ‖w τ‖) ^ (2 * n + 4))⁻¹ * (1 + ‖w τ‖)⁻¹ := by
      intro τ
      have := (hx τ).ne'
      rw [hK, div_pow, pow_succ]
      field_simp
    simp only [e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← hd]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.prod_inv_distrib]
    have h1 := hΛ w (hs w hw).1 (hs w hw).2
    have h2 : ∏ τ, ‖w τ‖ ≤ ∏ τ, (1 + ‖w τ‖) :=
      Finset.prod_le_prod (fun τ _ => norm_nonneg _) fun τ _ => by linarith
    exact inv_anti₀ hR0 (h1.trans h2)
  calc ∑ w ∈ s, ∏ τ, (((1 + ‖w τ‖) / 3) ^ (2 * n + 5))⁻¹
      ≤ ∑ w ∈ s, K ^ d * (∏ τ, ((1 + ‖w τ‖) ^ (2 * n + 4))⁻¹) * R⁻¹ := Finset.sum_le_sum hterm
    _ = K ^ d * (∑ w ∈ s, ∏ τ, ((1 + ‖w τ‖) ^ (2 * n + 4))⁻¹) * R⁻¹ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ K ^ d * ((3 / 2) ^ (2 * n + 4) * ((n : ℝ) / 2 * 4 ^ n)) ^ d * R⁻¹ := by
      gcongr
    _ = (K * ((3 / 2) ^ (2 * n + 4) * ((n : ℝ) / 2 * 4 ^ n))) ^ d * R⁻¹ := by
      rw [mul_pow K]
    _ ≤ Real.exp (6 * n + 9) ^ d * R⁻¹ := by
      gcongr
      exact const_le_exp n
    _ = Real.exp ((6 * n + 9) * Fintype.card ι) / R := by
      rw [div_eq_mul_inv, mul_comm (6 * (n : ℝ) + 9), Real.exp_nat_mul]
end GlobalTheory.ProdNormSum
