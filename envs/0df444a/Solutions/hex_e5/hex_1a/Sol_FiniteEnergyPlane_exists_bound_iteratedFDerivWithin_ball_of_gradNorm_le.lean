-- Prove2me | solution 1 for FiniteEnergyPlane.exists_bound_iteratedFDerivWithin_ball_of_gradNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T20:09:51.25662+00:00
-- url     : https://prove2.me/submissions/8e47d1d0-f586-462a-883d-ba4537816415

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Theorems.hex_0b.hex_29.Thm_FiniteEnergyPlane_norm_iteratedFDerivWithin_comp_add_smul
import Theorems.hex_09.hex_03.Thm_FiniteEnergyPlane_sobolevNorm_one_le_of_norm_le
import Theorems.hex_34.hex_09.Thm_JHolomorphic_bounded_iteratedFDeriv_of_sobolevNorm_le
import Theorems.hex_45.hex_9f.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_add_smul
import Theorems.hex_cd.hex_41.Thm_FiniteEnergyPlane_norm_fderiv_le_mul_gradNorm
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_86.hex_2d.Thm_FiniteEnergyPlane_exists_isCompact_mapsTo_halfPlane_of_gradNorm_le



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

set_option maxHeartbeats 1000000 in
theorem bpbn_loci {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (v : ℕ → ℂ → V n) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ ‖z‖ < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ energySurface H)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2)
    (z₀ : ℂ) (hz₀ : 0 < z₀.im) :
    ∃ δ > 0, ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball z₀ δ,
      ‖iteratedFDerivWithin ℝ m (v k) {z : ℂ | 0 ≤ z.im} z‖ ≤ M := by
  obtain ⟨hJa, -, haC, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  set r : ℝ := z₀.im / 2 with hr_def
  have hr : 0 < r := by positivity
  have hpos : ∀ z ∈ closedBall z₀ r, 0 < z.im := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 : |(z - z₀).im| ≤ ‖z - z₀‖ := Complex.abs_im_le_norm _
    rw [Complex.sub_im] at h1
    have := (abs_le.1 (h1.trans hz)).1
    linarith
  have hQ0 : closedBall z₀ r ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => (hpos z hz).le
  obtain ⟨K', hK'c, hK'0, hev⟩ := exists_isCompact_mapsTo_halfPlane_of_gradNorm_le H hH v R hR
    (fun k => (hv k).of_le (by simp)) hv₀ hb hgrad (closedBall z₀ r) hQ0 (isCompact_closedBall _ _)
  obtain ⟨A, hA⟩ := hK'c.exists_bound_of_continuousOn (haC.continuousOn.mono hK'0)
  obtain ⟨Mg, hMg⟩ := norm_fderiv_le_mul_gradNorm H hH J hJ A
  obtain ⟨B, hB⟩ := hK'c.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev.and (hR.eventually_gt_atTop (‖z₀‖ + r)))
  set u : ℕ → ℂ → V n := fun ν ζ => v (ν + N) (z₀ + r • ζ) with hu_def
  -- points of the unit disc go to the closed ball, inside the domains
  have hmem : ∀ ν, ∀ ζ ∈ ball (0 : ℂ) 1, z₀ + r • ζ ∈ closedBall z₀ r ∧
      0 < (z₀ + r • ζ).im ∧ ‖z₀ + r • ζ‖ < R (ν + N) := by
    intro ν ζ hζ
    rw [mem_ball_zero_iff] at hζ
    have hn : ‖r • ζ‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      nlinarith [norm_nonneg ζ]
    have hc : z₀ + r • ζ ∈ closedBall z₀ r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hn.le
    refine ⟨hc, hpos _ hc, ?_⟩
    calc ‖z₀ + r • ζ‖ ≤ ‖z₀‖ + ‖r • ζ‖ := norm_add_le _ _
      _ < ‖z₀‖ + r := by linarith
      _ < R (ν + N) := (hN (ν + N) (by omega)).2
  have hsm : ContDiff ℝ ∞ (fun ζ : ℂ => z₀ + r • ζ) := by fun_prop
  have hu : ∀ ν, ContDiffOn ℝ ∞ (u ν) (ball 0 1) := by
    intro ν
    exact (hv (ν + N)).comp hsm.contDiffOn fun ζ hζ =>
      ⟨(hmem ν ζ hζ).2.1.le, (hmem ν ζ hζ).2.2⟩
  have hholu : ∀ ν, JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) (u ν) := by
    intro ν ζ hζ
    exact (isJHolomorphicOn_comp_add_smul (Jtilde H J) _ (v (ν + N)) (hhol (ν + N)) z₀ r).1 ζ
      ⟨(hmem ν ζ hζ).2.1, (hmem ν ζ hζ).2.2⟩
  have hmaps : ∀ ν, Set.MapsTo (u ν) (ball 0 1) K' := fun ν ζ hζ =>
    (hN (ν + N) (by omega)).1 (hmem ν ζ hζ).1
  -- pointwise bounds for the Sobolev norm
  have hgn : ∀ k, ∀ z : ℂ, 0 ≤ gradNorm H (v k) z := fun k z =>
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hderu : ∀ ν, ∀ ζ ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (u ν) ζ‖ ≤ r * (|Mg| * 2) := by
    intro ν ζ hζ
    obtain ⟨hc, him, hlt⟩ := hmem ν ζ hζ
    have hfd := (isJHolomorphicOn_comp_add_smul (Jtilde H J) _ (v (ν + N)) (hhol (ν + N))
      z₀ r).2 ζ ⟨him, hlt⟩
    have hdiff : DifferentiableAt ℝ (v (ν + N)) (z₀ + r • ζ) := (hhol (ν + N) _ ⟨him, hlt⟩).1
    have hK : v (ν + N) (z₀ + r • ζ) ∈ K' := (hN (ν + N) (by omega)).1 hc
    have h1 := hMg (v (ν + N)) (z₀ + r • ζ) hdiff (hK'0 hK) (by simpa using hA _ hK)
    have h2 := hgrad (ν + N) _ him hlt
    have h3 : Mg * gradNorm H (v (ν + N)) (z₀ + r • ζ) ≤ |Mg| * 2 := by
      calc Mg * gradNorm H (v (ν + N)) (z₀ + r • ζ)
          ≤ |Mg| * gradNorm H (v (ν + N)) (z₀ + r • ζ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hgn _ _)
        _ ≤ |Mg| * 2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    change ‖fderiv ℝ (fun w => v (ν + N) (z₀ + r • w)) ζ‖ ≤ _
    rw [hfd, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (h1.trans h3) hr.le
  obtain ⟨C, hC⟩ := sobolevNorm_one_le_of_norm_le (E := V n) (ENNReal.ofReal 3) (ball (0 : ℂ) 1)
    measurableSet_ball measure_ball_lt_top.ne (max B (r * (|Mg| * 2)))
  have hCu : ∀ ν, DbarRegularity.sobolevNorm 1 (ENNReal.ofReal 3) (ball 0 1) (u ν) ≤ C := by
    intro ν
    refine hC (u ν) fun ζ hζ => ⟨(hB _ (hmaps ν hζ)).trans (le_max_left _ _),
      (hderu ν ζ hζ).trans (le_max_right _ _)⟩
  have hconst : JHolomorphic.TendstoCInftyLocOn (fun _ : ℕ => Jtilde H J) (Jtilde H J)
      {y : V n | y ≠ 0} := fun K _ _ m =>
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ x _ => by simpa using hε
  have hbd := JHolomorphic.bounded_iteratedFDeriv_of_sobolevNorm_le 3 (by norm_num) (Jtilde H J)
    (fun _ => Jtilde H J) {y : V n | y ≠ 0} K' hJa (fun _ => hJa) hconst hK'c hK'0 u hu hholu hmaps
    C hCu (closedBall 0 (1 / 2)) (closedBall_subset_ball (by norm_num)) (isCompact_closedBall _ _)
  refine ⟨r / 2, by positivity, fun m => ?_⟩
  obtain ⟨M, hM⟩ := hbd m
  refine ⟨|r⁻¹| ^ m * M, ?_⟩
  filter_upwards [eventually_ge_atTop N] with k hk z hz
  obtain ⟨ν, rfl⟩ : ∃ ν, k = ν + N := ⟨k - N, by omega⟩
  set c' : ℂ := -(r⁻¹ • z₀) with hc'
  have hfun : v (ν + N) = fun z => u ν (c' + r⁻¹ • z) := by
    funext z
    simp only [hu_def, hc']
    congr 1
    rw [smul_add, smul_neg, smul_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, one_smul]
    abel
  set P : Set ℂ := {z | c' + r⁻¹ • z ∈ ball (0 : ℂ) 1} with hP
  have hPo : IsOpen P :=
    IsOpen.preimage (f := fun z : ℂ => c' + r⁻¹ • z) (by fun_prop) isOpen_ball
  have hback : ∀ z : ℂ, z₀ + r • (c' + r⁻¹ • z) = z := by
    intro z
    rw [hc', smul_add, smul_neg, smul_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, one_smul]
    abel
  have hPH : P ⊆ {z : ℂ | 0 ≤ z.im} := by
    intro z hzP
    have := (hmem ν _ hzP).2.1
    rw [hback] at this
    exact this.le
  have hzc : ‖c' + r⁻¹ • z‖ ≤ 1 / 2 := by
    have : c' + r⁻¹ • z = r⁻¹ • (z - z₀) := by rw [hc', smul_sub]; abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    rw [mem_ball, dist_eq_norm] at hz
    rw [inv_mul_le_iff₀ hr]
    linarith
  have hzP : z ∈ P := by
    show c' + r⁻¹ • z ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff]
    linarith
  rw [← iteratedFDerivWithin_inter_open hPo hzP, Set.inter_eq_right.2 hPH, hfun,
    norm_iteratedFDerivWithin_comp_add_smul (u ν) (ball 0 1) isOpen_ball.uniqueDiffOn c' r⁻¹
      (inv_ne_zero hr.ne') m z hzP,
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
    (v : ℕ → ℂ → V n) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ ‖z‖ < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ energySurface H)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2)
    (z₀ : ℂ) (hz₀ : 0 < z₀.im) :
    ∃ δ > 0, ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball z₀ δ,
      ‖iteratedFDerivWithin ℝ m (v k) {z : ℂ | 0 ≤ z.im} z‖ ≤ M :=
  bpbn_loci H hH J hJ v R hR hv hv₀ hhol hb hgrad z₀ hz₀
