-- Prove2me | solution 1 for FiniteEnergyPlane.hasLoopWind_xiCoordC_fderiv_charField
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T17:05:34.039829+00:00
-- url     : https://prove2.me/submissions/0799694a-60d1-412c-946b-7605d79514d2

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_d4.hex_5b.Thm_FiniteEnergyPlane_hasLoopWind_comp_of_hasLoopWind_ccwLoop
import Theorems.hex_29.hex_75.Thm_FiniteEnergyPlane_exists_hasLoopWind_re_mul_add_im_mul_of_det_pos
import Theorems.hex_25.hex_83.Thm_FiniteEnergyPlane_im_conj_xiCoordC_mul
import Theorems.hex_a7.hex_11.Thm_FiniteEnergyPlane_charField_div_eq_omega0
import Theorems.hex_35.hex_25.Thm_FiniteEnergyPlane_continuousAt_xiCoordC
import Theorems.hex_a9.hex_49.Thm_FiniteEnergyPlane_eq_xiCoordC_smul_xiFrame
import Theorems.hex_85.hex_86.Thm_FiniteEnergyPlane_contDiff_charField



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem crxz_xiCoordC_lin (H : V 1 → ℝ) (x u w : V 1) (a b : ℝ) :
    xiCoordC H x (a • u + b • w) = (a : ℂ) * xiCoordC H x u + (b : ℂ) * xiCoordC H x w := by
  apply Complex.ext <;>
  simp [xiCoordC, HryniewiczCriterion.xiCoords, HryniewiczCriterion.omega0, toR4] <;> ring

theorem crxz_liouville_lin {n : ℕ} (x u w : V n) (a b : ℝ) :
    liouville x (a • u + b • w) = a * liouville x u + b * liouville x w := by
  simp only [liouville, omega0, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : ∑ k, j0 x k * (a * u k + b * w k) = a * ∑ k, j0 x k * u k + b * ∑ k, j0 x k * w k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]; ring

theorem crxz_trace_eq (A : ℂ →L[ℝ] ℂ) : LinearMap.trace ℝ ℂ (A : ℂ →ₗ[ℝ] ℂ) =
    (A 1).re + (A Complex.I).im := by
  rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

theorem hasLoopWind_xiCoordC_fderiv_charField_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (c : ℝ → ℂ) (hc : ∀ t, c t ∈ ball (0 : ℂ) 1)
    (hw : HasLoopWind (fun t => c t - z₀) 1) :
    HasLoopWind (fun t => xiCoordC H (e (c t)) (fderiv ℝ e (c t) (charField e (c t)))) 1 := by
  obtain ⟨heC, hρ1, hmaps, -, hinj⟩ := he
  obtain ⟨hz₀1, hzero, a, b, ha, hb, htr, hdt⟩ := hz₀
  have hHC : ContDiff ℝ 1 H := hH.1.of_le (by exact_mod_cast le_top)
  have he1 : ContDiff ℝ 1 e := heC.of_le (by exact_mod_cast le_top)
  set V := charField e with hVdef
  have hVc : ContDiff ℝ ∞ V := contDiff_charField e heC
  have hV1 : ContDiff ℝ 1 V := hVc.of_le (by exact_mod_cast le_top)
  have hsub : ball (0 : ℂ) 1 ⊆ ball 0 ρ := ball_subset_ball hρ1.le
  have hH1 : ∀ z ∈ ball (0 : ℂ) ρ, H (e z) = 1 := fun z hz => hmaps hz
  -- tangency to `S`
  have htan : ∀ z ∈ ball (0 : ℂ) ρ, ∀ v, fderiv ℝ H (e z) (fderiv ℝ e z v) = 0 := by
    intro z hz v
    have hloc : (fun z => H (e z)) =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy => hH1 y hy
    have h1 : fderiv ℝ (fun z => H (e z)) z = 0 := by
      rw [hloc.fderiv_eq (𝕜 := ℝ)]; simp
    have h2 : fderiv ℝ (fun z => H (e z)) z = (fderiv ℝ H (e z)).comp (fderiv ℝ e z) :=
      fderiv_comp z ((hHC.differentiable (by simp)) _) ((he1.differentiable (by simp)) _)
    have := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (h2.symm.trans h1)
    simpa using this
  -- the characteristic direction in coordinates
  have hdecomp : ∀ z, fderiv ℝ e z (V z) = (V z).re • ds e z + (V z).im • dt e z := by
    intro z
    have hv : V z = (V z).re • (1 : ℂ) + (V z).im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]; rfl
  set χs : ℂ → ℂ := fun z => xiCoordC H (e z) (ds e z) with hχs
  set χt : ℂ → ℂ := fun z => xiCoordC H (e z) (dt e z) with hχt
  set G : ℂ → ℂ := fun z => xiCoordC H (e z) (fderiv ℝ e z (V z)) with hG
  have hF : ∀ z, G z = ((V z).re : ℂ) * χs z + ((V z).im : ℂ) * χt z := by
    intro z; simp only [hG, hχs, hχt]; rw [hdecomp, crxz_xiCoordC_lin]
  -- nonvanishing away from `z₀`
  have hG0 : ∀ z ∈ ball (0 : ℂ) 1, z ≠ z₀ → G z ≠ 0 := by
    intro z hz hzz h
    have hzρ := hsub hz
    have hVz : V z ≠ 0 := fun h' => hzz ((hzero z hzρ).1 h')
    have hw0 : fderiv ℝ e z (V z) ≠ 0 := fun h' =>
      hVz (hinj z hzρ (h'.trans (map_zero _).symm))
    have hxi : IsInXi H (e z) (fderiv ℝ e z (V z)) := by
      refine ⟨?_, htan z hzρ _⟩
      rw [hdecomp, crxz_liouville_lin]
      simp only [hVdef, charField]
      ring
    have := eq_xiCoordC_smul_xiFrame H hH (hH1 z hzρ) hxi
    simp only [hG] at h
    rw [h] at this
    simp at this
    exact hw0 this
  -- continuity
  have hdsc : Continuous (fun z => ds e z) := by
    simp only [ds]
    exact (heC.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdtc : Continuous (fun z => dt e z) := by
    simp only [dt]
    exact (heC.continuous_fderiv (by simp)).clm_apply continuous_const
  have hGc : ContinuousOn G (ball (0 : ℂ) 1 \ {z₀}) := by
    intro z hz
    exact (continuousAt_xiCoordC H hH heC.continuous.continuousAt
      (((heC.continuous_fderiv (by simp)).clm_apply hVc.continuous).continuousAt)
      (hH1 z (hsub hz.1))).continuousWithinAt
  -- local computation at `z₀`
  set R : ℝ := 1 - ‖z₀‖ with hR
  have hRpos : 0 < R := by rw [mem_ball, dist_zero_right] at hz₀1; linarith
  have hball : ball z₀ R ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball, dist_zero_right]
    rw [mem_ball, dist_eq_norm] at hz
    have := norm_le_norm_add_norm_sub' z z₀
    have h2 : ‖z - z₀‖ = ‖z - z₀‖ := rfl
    linarith [norm_sub_rev z z₀]
  have hχsc : ContinuousOn χs (ball z₀ R) := fun z hz =>
    (continuousAt_xiCoordC H hH heC.continuous.continuousAt hdsc.continuousAt
      (hH1 z (hsub (hball hz)))).continuousWithinAt
  have hχtc : ContinuousOn χt (ball z₀ R) := fun z hz =>
    (continuousAt_xiCoordC H hH heC.continuous.continuousAt hdtc.continuousAt
      (hH1 z (hsub (hball hz)))).continuousWithinAt
  have hz₀ρ : z₀ ∈ ball (0 : ℂ) ρ := hsub hz₀1
  have hV0 : V z₀ = 0 := (hzero z₀ hz₀ρ).2 rfl
  have hlt : liouville (e z₀) (dt e z₀) = 0 := by
    have := congrArg Complex.re hV0; simpa [hVdef, charField] using this
  have hls : liouville (e z₀) (ds e z₀) = 0 := by
    have := congrArg Complex.im hV0; simpa [hVdef, charField] using this
  have hpq : 0 < (starRingEnd ℂ (χs z₀) * χt z₀).im := by
    simp only [hχs, hχt]
    rw [im_conj_xiCoordC_mul H hH (hH1 z₀ hz₀ρ) ⟨hls, htan z₀ hz₀ρ 1⟩
      ⟨hlt, htan z₀ hz₀ρ Complex.I⟩, ← charField_div_eq_omega0 e heC z₀, ← crxz_trace_eq,
      ← hVdef, htr]
    linarith
  have hdet : 0 < LinearMap.det (fderiv ℝ V z₀ : ℂ →ₗ[ℝ] ℂ) := by
    rw [hdt]; exact mul_pos ha hb
  obtain ⟨r, hr, hloc⟩ := exists_hasLoopWind_re_mul_add_im_mul_of_det_pos V χs χt z₀ R hRpos hV1
    hV0 hdet hχsc hχtc hpq
  set τ : ℝ := min (r / 2) (R / 2) with hτ
  have hτpos : 0 < τ := lt_min (by linarith) (by linarith)
  have hτr : τ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hτR : τ < R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsph : sphere z₀ τ ⊆ ball (0 : ℂ) 1 := fun z hz =>
    hball (by rw [mem_ball, mem_sphere.1 hz]; exact hτR)
  have hk : HasLoopWind (fun t => G (z₀ + ccwLoop τ t)) 1 := by
    have := hloc τ ⟨hτpos, hτr⟩
    convert this using 2 with t
    exact hF _
  exact hasLoopWind_comp_of_hasLoopWind_ccwLoop G (ball 0 1) (convex_ball 0 1) z₀ τ hτpos hsph
    hGc hG0 hk c hc hw

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (c : ℝ → ℂ) (hc : ∀ t, c t ∈ ball (0 : ℂ) 1)
    (hw : HasLoopWind (fun t => c t - z₀) 1) :
    HasLoopWind (fun t => xiCoordC H (e (c t)) (fderiv ℝ e (c t) (charField e (c t)))) 1 :=
  hasLoopWind_xiCoordC_fderiv_charField_aux H hH e ρ he z₀ hz₀ c hc hw
