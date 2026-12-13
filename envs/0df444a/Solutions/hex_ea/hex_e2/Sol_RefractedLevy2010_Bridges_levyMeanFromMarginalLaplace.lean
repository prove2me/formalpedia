-- Prove2me | solution 1 for RefractedLevy2010.Bridges.levyMeanFromMarginalLaplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:52:28.821002+00:00
-- url     : https://prove2.me/submissions/2ae0c3f1-cd91-40b4-8a4e-1cab5956beb4

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 700000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hm : Integrable (X.X 1) P) :
    HasDerivWithinAt X.ψ (∫ ω, X.X 1 ω ∂P) (Ici 0) 0 := by
  letI := X.isProbability
  let Z := X.X 1
  let M (θ : ℝ) := ∫ ω,Real.exp (θ*Z ω) ∂P
  let S (θ : ℝ) (ω : Ω) := (Real.exp (θ*Z ω)-1)/θ
  have hZ : Measurable Z := (X.adapted 1).mono (𝓕.le 1) le_rfl
  have hM0 : M 0 = 1 := by simp [M]
  have hMi (θ : ℝ) (hθ : 0 ≤ θ) : Integrable (fun ω => Real.exp (θ*Z ω)) P :=
    (X.laplace 1 θ hθ).1
  have hML (θ : ℝ) (hθ : 0 ≤ θ) : M θ = Real.exp (X.ψ θ) := by
    simpa only [M,Z,NNReal.coe_one,one_mul,SpectrallyNegativeLevy.ψ] using (X.laplace 1 θ hθ).2
  have bound (z θ : ℝ) (hθ : 0 < θ) (ht : θ < 1) :
      |(Real.exp (θ*z)-1)/θ| ≤ |z|+Real.exp (2*z) := by
    let g (t : ℝ) := Real.exp (t*z)
    obtain ⟨c,hc,H⟩ := exists_deriv_eq_slope g hθ (by unfold g; fun_prop) (by unfold g; fun_prop)
    have hD : deriv g c = Real.exp (c*z)*z :=
      (((hasDerivAt_id c).mul_const z).exp.deriv).trans (by simp)
    rw [hD] at H
    have He : (Real.exp (θ*z)-1)/θ = Real.exp (c*z)*z := by
      simpa only [g,zero_mul,Real.exp_zero,sub_zero] using H.symm
    rw [He,abs_mul,abs_of_pos (Real.exp_pos _)]
    by_cases hz : 0 ≤ z
    · have hcz : c*z ≤ z := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc.2.trans ht).le hz
      calc
        _ ≤ Real.exp z*Real.exp z :=
          mul_le_mul (Real.exp_le_exp.mpr hcz) (by rw [abs_of_nonneg hz]; exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (abs_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (2*z) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := le_add_of_nonneg_left (abs_nonneg _)
    · have hcz : c*z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.1.le (le_of_not_ge hz)
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr hcz)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
  have hS : Tendsto (fun θ : ℝ => ∫ ω,S θ ω ∂P) (𝓝[>] 0) (𝓝 (∫ ω,Z ω ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ω => |Z ω|+Real.exp (2*Z ω))
    · exact Eventually.of_forall fun θ => (((measurable_const.mul hZ).exp.sub_const 1).div_const θ).aestronglyMeasurable
    · have HH : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
      exact HH.mono (fun θ hθ => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact bound (Z ω) θ hθ.1 hθ.2)
    · exact hm.abs.add (hMi 2 (by norm_num))
    · exact Eventually.of_forall fun ω => by
        have hD := (((hasDerivAt_id (0 : ℝ)).mul_const (Z ω)).exp)
        have hD' : HasDerivWithinAt (fun t => Real.exp (t*Z ω)) (Z ω) (Ioi 0) 0 := by
          simpa only [id_eq,zero_mul,Real.exp_zero,one_mul] using (hD.hasDerivWithinAt (s := Ioi (0 : ℝ)))
        have hL := (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi (a := (0 : ℝ)))).mp hD'
        refine hL.congr ?_
        intro t
        rw [slope_def_field,zero_mul,Real.exp_zero,sub_zero]
  have hM : HasDerivWithinAt M (∫ ω,Z ω ∂P) (Ici 0) 0 := by
    apply hasDerivWithinAt_iff_tendsto_slope.mpr
    have hE : Ici (0 : ℝ) \ ({0} : Set ℝ) = Ioi 0 := by ext x; simp [lt_iff_le_and_ne,ne_comm]
    rw [hE]
    refine hS.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ ht
    rw [slope_def_field,hM0,sub_zero]
    dsimp only [S,M]
    rw [integral_div,integral_sub (hMi θ ht.le) (integrable_const _)]
    simp
  have hL := hM.log (by rw [hM0]; norm_num)
  have h0 : X.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ,laplaceExponent]
  have hE (θ : ℝ) (ht : θ ∈ Ici 0) : Real.log (M θ) = X.ψ θ := by
    rw [hML θ ht,Real.log_exp]
  have hL' : HasDerivWithinAt (fun θ => Real.log (M θ)) (∫ ω,Z ω ∂P) (Ici 0) 0 := by
    simpa only [hM0,div_one] using hL
  exact hL'.congr (fun t ht => (hE t ht).symm) (hE 0 (mem_Ici.mpr le_rfl)).symm
