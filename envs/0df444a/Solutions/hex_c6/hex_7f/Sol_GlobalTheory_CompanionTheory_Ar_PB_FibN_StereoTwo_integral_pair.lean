-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FibN.StereoTwo.integral_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:44:32.759175+00:00
-- url     : https://prove2.me/submissions/8fc81f90-3105-4024-8a3b-628d2dddfccc

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_e2.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreFubini
import Definitions.hex_d0.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SphereMeasureStereographicIntegralStatement
import Definitions.hex_35.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_XiPotentialHessianDecompositionStatement
import Definitions.hex_8b.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDiscriminantCofactorExpansionStatement
import Definitions.hex_89.hex_54.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EvalW
import Definitions.hex_e0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SpherePairLogSineMoment
import Theorems.hex_bb.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibN_StereoTwo_measurable_dens
import Theorems.hex_b1.hex_5c.Thm_PositivityTheory_Xgp_fib_hess_J_comp
import Theorems.hex_b7.hex_35.Thm_PositivityTheory_Xgp_fib_hess_J_mul
import Theorems.hex_c5.hex_f8.Thm_PositivityTheory_Xgp_fib_stereo_map_stereo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.PB.FibN ReciprocityTheory.ChartRestriction.G.AI GroundTheory.Heights₂.Heights.Inter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FibN GlobalTheory.CompanionTheory.Ar.PB.FibN.StereoTwo
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.FibN.StereoTwo
theorem _root_.solution (Φ : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ) (hΦ : Measurable Φ) :
    ∫ p : ℂ × ℂ, dens p.1 * dens p.2 * Φ (nS p.1, nS p.2) =
      ∫ p : S2 × S2, Φ (crd p.1, crd p.2) ∂(sphereMeasure.prod sphereMeasure) := by
  have := FibreLocal.isProbabilityMeasure_sphere
  have hc := continuous_crd.measurable
  have hn := measurable_nS
  have hmap : (stereoMeasure.prod stereoMeasure).map (Prod.map nS nS) =
      (sphereMeasure.prod sphereMeasure).map (Prod.map crd crd) := by
    rw [← Measure.map_prod_map _ _ hn hn, ← Measure.map_prod_map _ _ hc hc, map_stereo]
  have hd : Measurable fun a => ENNReal.ofReal (dens a) := ENNReal.measurable_ofReal.comp measurable_dens
  have hprod : stereoMeasure.prod stereoMeasure =
      (volume : Measure (ℂ × ℂ)).withDensity
        (fun p => ENNReal.ofReal (dens p.1) * ENNReal.ofReal (dens p.2)) := by
    rw [stereoMeasure, prod_withDensity hd hd]
    rfl
  have hL : ∫ p : ℂ × ℂ, dens p.1 * dens p.2 * Φ (nS p.1, nS p.2) =
      ∫ p, Φ (Prod.map nS nS p) ∂(stereoMeasure.prod stereoMeasure) := by
    rw [hprod, integral_withDensity_eq_integral_toReal_smul₀
      (by exact ((hd.comp measurable_fst).mul (hd.comp measurable_snd)).aemeasurable)
      (Eventually.of_forall fun p => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    beta_reduce
    rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (dens_nonneg _),
      ENNReal.toReal_ofReal (dens_nonneg _)]
    rfl
  rw [hL, ← integral_map (hn.prodMap hn).aemeasurable hΦ.aestronglyMeasurable, hmap,
    integral_map (hc.prodMap hc).aemeasurable hΦ.aestronglyMeasurable]
  rfl
end GlobalTheory.CompanionTheory.Ar.PB.FibN.StereoTwo
