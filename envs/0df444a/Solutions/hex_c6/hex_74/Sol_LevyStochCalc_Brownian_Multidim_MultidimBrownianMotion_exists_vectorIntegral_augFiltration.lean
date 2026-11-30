-- Prove2me | solution 1 for LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.exists_vectorIntegral_augFiltration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:54:14.180589+00:00
-- url     : https://prove2.me/submissions/f4969872-fba1-4372-be63-be6d5f36b506

import Definitions.hex_d3.hex_b9.Def_LevyStochCalc_Brownian_PRPBrownian_F000
import Definitions.hex_e9.hex_5e.Def_LevyStochCalc_Brownian_PRPPerpBridge_F000
import Theorems.hex_21.hex_60.Thm_LevyStochCalc_Brownian_Ito_ae_eq_zero_of_perpItoIntegrals_augFiltration
import Theorems.hex_91.hex_54.Thm_LevyStochCalc_Brownian_Ito_integral_mul_stochasticIntegral_eq_zero
import Theorems.hex_dd.hex_4c.Thm_LevyStochCalc_Brownian_Multidim_MultidimBrownianMotion_exists_vectorIntegral_of_mean_zero
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion
open LevyStochCalc.Brownian.Ito
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
theorem _root_.solution (W : MultidimBrownianMotion P d) {T : ℝ} (hT : 0 < T)
    {Z : Ω → ℝ} (hZ2 : MemLp Z 2 P)
    (hZm : AEStronglyMeasurable[augFiltration W.naturalFiltration P T] Z P)
    (hZ0 : ∫ ω, Z ω ∂P = 0) :
    ∃ G : ∀ _ : Fin d, HorizonIntegrand P (augFiltration W.naturalFiltration P) T,
      Z =ᵐ[P] vectorIntegral W (isBrownianFiltration_augNatural W) G := by
  refine exists_vectorIntegral_of_mean_zero W (isBrownianFiltration_augNatural W) hT ?_ hZ2 hZm
    hZ0
  intro r hr2 hrm hr0 hrperp
  obtain ⟨y, hym, hyae⟩ := hrm
  have hy2 : MemLp y 2 P := hr2.ae_eq hyae
  have hy0 : ∫ ω, y ω ∂P = 0 := by rw [← integral_congr_ae hyae]; exact hr0
  have hyperp : ∀ (i : Fin d) (G : HorizonIntegrand P (augFiltration W.naturalFiltration P) T),
      ∫ ω, y ω * G.integral (W.W i) (isBrownianFiltration_augNatural W i) ω ∂P = 0 := by
    intro i G
    rw [← hrperp i G]
    refine integral_congr_ae ?_
    filter_upwards [hyae] with ω e
    rw [e]
  have hZc2 : MemLp (fun ω => ((y ω : ℂ))) 2 P := by
    refine ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable hy2.1, ?_⟩
    rw [eLpNorm_congr_norm_ae
      (Filter.Eventually.of_forall fun ω => Complex.norm_real (y ω))]
    exact hy2.2
  have hZc0 : ∫ ω, ((y ω : ℂ)) ∂P = 0 := by
    rw [integral_complex_ofReal, hy0, Complex.ofReal_zero]
  have hZcT : StronglyMeasurable[augFiltration W.naturalFiltration P T]
      fun ω => ((y ω : ℂ)) := Complex.continuous_ofReal.comp_stronglyMeasurable hym
  have hperp : ∀ i : Fin d, PerpItoIntegrals (W.W i) (augFiltration W.naturalFiltration P)
      (isBrownianFiltration_augFiltration (W.isBrownianFiltration_natural i))
      fun ω => ((y ω : ℂ)) := by
    intro i
    refine ⟨fun K hm hp hq t ht => ?_⟩
    have hreal := integral_mul_stochasticIntegral_eq_zero (W.W i)
      (isBrownianFiltration_augNatural W i) hT hy2 hym.aestronglyMeasurable (hyperp i)
      K hm hp hq ht
    have hcast : (fun ω => ((y ω : ℂ)) * ((stochasticIntegralBrownian (W.W i)
          (augFiltration W.naturalFiltration P)
          (isBrownianFiltration_augFiltration (W.isBrownianFiltration_natural i))
          K hm hp hq t ω : ℝ) : ℂ))
        = fun ω => ((y ω * stochasticIntegralBrownian (W.W i)
          (augFiltration W.naturalFiltration P)
          (isBrownianFiltration_augFiltration (W.isBrownianFiltration_natural i))
          K hm hp hq t ω : ℝ) : ℂ) := by
      funext ω
      rw [Complex.ofReal_mul]
    rw [hcast, integral_complex_ofReal, hreal, Complex.ofReal_zero]
  have hzero := ae_eq_zero_of_perpItoIntegrals_augFiltration W hZc2 hperp hZc0 hT.le hZcT
  refine hyae.trans ?_
  filter_upwards [hzero] with ω e
  have he : ((y ω : ℂ)) = 0 := e
  exact_mod_cast he
end LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion
