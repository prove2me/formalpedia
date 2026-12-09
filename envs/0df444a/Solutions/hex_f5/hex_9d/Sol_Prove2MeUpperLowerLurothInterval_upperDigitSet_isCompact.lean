-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.upperDigitSet_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T10:34:59.81765+00:00
-- url     : https://prove2.me/submissions/fa029c97-49aa-4178-9d26-c3beefef68e0

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval

open Prove2MeUpperLowerLurothInterval
open scoped BigOperators

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    IsCompact (upperDigitSet k) := by
  let K : Set (ℕ → ℕ) := Set.pi Set.univ (fun _ => Set.Icc 2 k)
  have himg : upperDigitSet k = lurothValue '' K := by
    ext x
    simp only [upperDigitSet, digitSet, Set.mem_setOf_eq, Set.mem_image, Set.mem_univ_pi,
      Set.mem_Icc, K]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d, hd, rfl⟩
  rw [himg]
  have hK : IsCompact K := isCompact_univ_pi (fun _ => (Set.finite_Icc 2 k).isCompact)
  let f : ℕ → (ℕ → ℕ) → ℝ := fun i d =>
    ((d i : ℝ) * ∏ j ∈ Finset.range i, (d j : ℝ) * ((d j : ℝ) - 1))⁻¹
  let u : ℕ → ℝ := fun i => (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i
  have hden_ge : ∀ i d, d ∈ K →
      (2 : ℝ) * (2 : ℝ) ^ i ≤ (d i : ℝ) * ∏ j ∈ Finset.range i, (d j : ℝ) * ((d j : ℝ) - 1) := by
    intro i d hdK
    have hd2 : ∀ j, (2 : ℝ) ≤ (d j : ℝ) := fun j => by
      exact_mod_cast (hdK j (Set.mem_univ j)).1
    have hprod_ge : (2 : ℝ) ^ i ≤ ∏ j ∈ Finset.range i, (d j : ℝ) * ((d j : ℝ) - 1) := by
      induction i with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Finset.prod_range_succ]
        have hdn : (2 : ℝ) ≤ (d n : ℝ) * ((d n : ℝ) - 1) := by nlinarith [hd2 n]
        exact mul_le_mul ih hdn (by norm_num) (le_trans (by positivity) ih)
    exact mul_le_mul (hd2 i) hprod_ge (by positivity) (by linarith [hd2 i])
  have hf_cont : ∀ i, ContinuousOn (f i) K := by
    intro i
    dsimp [f]
    apply ContinuousOn.inv₀
    · apply Continuous.continuousOn
      apply Continuous.mul
      · exact continuous_of_discreteTopology.comp (continuous_apply i)
      · apply continuous_finset_prod
        intro j _
        exact (continuous_of_discreteTopology.comp (continuous_apply j)).mul
          ((continuous_of_discreteTopology.comp (continuous_apply j)).sub continuous_const)
    · intro d hdK
      have hge := hden_ge i d hdK
      have hpos : (0 : ℝ) < (2 : ℝ) * (2 : ℝ) ^ i := by positivity
      linarith
  have hu_sum : Summable u :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 : ℝ)⁻¹
  have hfu : ∀ i, ∀ d ∈ K, ‖f i d‖ ≤ u i := by
    intro i d hdK
    have hge := hden_ge i d hdK
    have hpos : (0 : ℝ) < (d i : ℝ) * ∏ j ∈ Finset.range i, (d j : ℝ) * ((d j : ℝ) - 1) :=
      lt_of_lt_of_le (by positivity) hge
    have hf_nonneg : 0 ≤ f i d := inv_nonneg.mpr hpos.le
    rw [Real.norm_of_nonneg hf_nonneg]
    have hpow_eq : u i = ((2 : ℝ) * (2 : ℝ) ^ i)⁻¹ := by
      dsimp [u]
      rw [mul_inv, inv_pow]
    rw [hpow_eq]
    exact inv_anti₀ (by positivity) hge
  have hcont : ContinuousOn lurothValue K :=
    continuousOn_tsum hf_cont hu_sum hfu
  exact hK.image_of_continuousOn hcont
