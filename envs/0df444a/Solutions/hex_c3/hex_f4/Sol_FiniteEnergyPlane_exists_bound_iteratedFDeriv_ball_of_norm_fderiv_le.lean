-- Prove2me | solution 1 for FiniteEnergyPlane.exists_bound_iteratedFDeriv_ball_of_norm_fderiv_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T13:22:58.621759+00:00
-- url     : https://prove2.me/submissions/87783e72-4a21-4f27-9505-d54aea8b070f

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Theorems.hex_0b.hex_29.Thm_FiniteEnergyPlane_norm_iteratedFDerivWithin_comp_add_smul
import Theorems.hex_09.hex_03.Thm_FiniteEnergyPlane_sobolevNorm_one_le_of_norm_le
import Theorems.hex_34.hex_09.Thm_JHolomorphic_bounded_iteratedFDeriv_of_sobolevNorm_le
import Theorems.hex_45.hex_9f.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_add_smul
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

set_option maxHeartbeats 1000000 in
theorem bps_loci {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (v : ℕ → ℂ → V n) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (K' : Set (V n)) (hK'c : IsCompact K') (hK'0 : K' ⊆ {y | y ≠ 0}) (C : ℝ)
    (hv : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (v k) (ball z₀ r))
    (hhol : ∀ᶠ k in atTop, JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball z₀ r) (v k))
    (hmaps : ∀ᶠ k in atTop, Set.MapsTo (v k) (ball z₀ r) K')
    (hder : ∀ᶠ k in atTop, ∀ z ∈ ball z₀ r, ‖fderiv ℝ (v k) z‖ ≤ C) :
    ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball z₀ (r / 4),
      ‖iteratedFDeriv ℝ m (v k) z‖ ≤ M := by
  obtain ⟨hJa, -, -, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  set s : ℝ := r / 2 with hs_def
  have hs : 0 < s := by positivity
  obtain ⟨B, hB⟩ := hK'c.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hv.and (hhol.and (hmaps.and hder)))
  set u : ℕ → ℂ → V n := fun ν ζ => v (ν + N) (z₀ + s • ζ) with hu_def
  have hmem : ∀ ζ ∈ ball (0 : ℂ) 1, z₀ + s • ζ ∈ ball z₀ r := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    nlinarith [norm_nonneg ζ]
  have hsm : ContDiff ℝ ∞ (fun ζ : ℂ => z₀ + s • ζ) := by fun_prop
  have hu : ∀ ν, ContDiffOn ℝ ∞ (u ν) (ball 0 1) := by
    intro ν
    exact (hN (ν + N) (by omega)).1.comp hsm.contDiffOn fun ζ hζ => hmem ζ hζ
  have hholu : ∀ ν, JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) (u ν) := by
    intro ν ζ hζ
    exact (isJHolomorphicOn_comp_add_smul (Jtilde H J) _ (v (ν + N))
      (hN (ν + N) (by omega)).2.1 z₀ s).1 ζ (hmem ζ hζ)
  have hmapsu : ∀ ν, Set.MapsTo (u ν) (ball 0 1) K' := fun ν ζ hζ =>
    (hN (ν + N) (by omega)).2.2.1 (hmem ζ hζ)
  have hderu : ∀ ν, ∀ ζ ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (u ν) ζ‖ ≤ s * |C| := by
    intro ν ζ hζ
    have hfd := (isJHolomorphicOn_comp_add_smul (Jtilde H J) _ (v (ν + N))
      (hN (ν + N) (by omega)).2.1 z₀ s).2 ζ (hmem ζ hζ)
    have h1 := (hN (ν + N) (by omega)).2.2.2 _ (hmem ζ hζ)
    change ‖fderiv ℝ (fun w => v (ν + N) (z₀ + s • w)) ζ‖ ≤ _
    rw [hfd, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (h1.trans (le_abs_self C)) hs.le
  obtain ⟨C', hC'⟩ := sobolevNorm_one_le_of_norm_le (E := V n) (ENNReal.ofReal 3) (ball (0 : ℂ) 1)
    measurableSet_ball measure_ball_lt_top.ne (max B (s * |C|))
  have hCu : ∀ ν, DbarRegularity.sobolevNorm 1 (ENNReal.ofReal 3) (ball 0 1) (u ν) ≤ C' := by
    intro ν
    refine hC' (u ν) fun ζ hζ => ⟨(hB _ (hmapsu ν hζ)).trans (le_max_left _ _),
      (hderu ν ζ hζ).trans (le_max_right _ _)⟩
  have hconst : JHolomorphic.TendstoCInftyLocOn (fun _ : ℕ => Jtilde H J) (Jtilde H J)
      {y : V n | y ≠ 0} := fun K _ _ m =>
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ x _ => by simpa using hε
  have hbd := JHolomorphic.bounded_iteratedFDeriv_of_sobolevNorm_le 3 (by norm_num) (Jtilde H J)
    (fun _ => Jtilde H J) {y : V n | y ≠ 0} K' hJa (fun _ => hJa) hconst hK'c hK'0 u hu hholu
    hmapsu C' hCu (closedBall 0 (1 / 2)) (closedBall_subset_ball (by norm_num))
    (isCompact_closedBall _ _)
  intro m
  obtain ⟨M, hM⟩ := hbd m
  refine ⟨|s⁻¹| ^ m * M, ?_⟩
  filter_upwards [eventually_ge_atTop N] with k hk z hz
  obtain ⟨ν, rfl⟩ : ∃ ν, k = ν + N := ⟨k - N, by omega⟩
  set c' : ℂ := -(s⁻¹ • z₀) with hc'
  have hfun : v (ν + N) = fun z => u ν (c' + s⁻¹ • z) := by
    funext z
    simp only [hu_def, hc']
    congr 1
    rw [smul_add, smul_neg, smul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, one_smul]
    abel
  set P : Set ℂ := {z | c' + s⁻¹ • z ∈ ball (0 : ℂ) 1} with hP
  have hPo : IsOpen P :=
    IsOpen.preimage (f := fun z : ℂ => c' + s⁻¹ • z) (by fun_prop) isOpen_ball
  have hzc : ‖c' + s⁻¹ • z‖ ≤ 1 / 2 := by
    have : c' + s⁻¹ • z = s⁻¹ • (z - z₀) := by rw [hc', smul_sub]; abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
    rw [mem_ball, dist_eq_norm] at hz
    rw [inv_mul_le_iff₀ hs]
    linarith
  have hzP : z ∈ P := by
    show c' + s⁻¹ • z ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff]
    linarith
  rw [← iteratedFDerivWithin_of_isOpen m hPo hzP, hfun,
    norm_iteratedFDerivWithin_comp_add_smul (u ν) (ball 0 1) isOpen_ball.uniqueDiffOn c' s⁻¹
      (inv_ne_zero hs.ne') m z hzP,
    iteratedFDerivWithin_of_isOpen m isOpen_ball hzP]
  exact mul_le_mul_of_nonneg_left (hM ν _ (by rw [mem_closedBall_zero_iff]; exact hzc))
    (pow_nonneg (abs_nonneg _) _)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (v : ℕ → ℂ → V n) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (K' : Set (V n)) (hK'c : IsCompact K') (hK'0 : K' ⊆ {y | y ≠ 0}) (C : ℝ)
    (hv : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (v k) (ball z₀ r))
    (hhol : ∀ᶠ k in atTop, JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball z₀ r) (v k))
    (hmaps : ∀ᶠ k in atTop, Set.MapsTo (v k) (ball z₀ r) K')
    (hder : ∀ᶠ k in atTop, ∀ z ∈ ball z₀ r, ‖fderiv ℝ (v k) z‖ ≤ C) :
    ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball z₀ (r / 4),
      ‖iteratedFDeriv ℝ m (v k) z‖ ≤ M :=
  bps_loci H hH J hJ v z₀ r hr K' hK'c hK'0 C hv hhol hmaps hder
