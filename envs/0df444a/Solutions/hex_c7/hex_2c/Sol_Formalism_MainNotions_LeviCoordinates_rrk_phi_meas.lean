-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.rrk_phi_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:32:44.387297+00:00
-- url     : https://prove2.me/submissions/948f0cba-ea04-4a52-a039-026dbce7e138

import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_4c.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyProjectorSectionLocal
import Definitions.hex_18.hex_ad.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkpCoefCont
import Theorems.hex_80.hex_7c.Thm_Formalism_MainNotions_LeviCoordinates_rrkp_coef_cont
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) : Measurable X.φ := by
  have he : Measurable X.e := (hX.1.2.2.2.2.2.2.1.1).continuous.measurable
  have hc : ∀ v, Measurable (coefOn (ε := X.I.ε v) (X.σ v) (X.w v) (X.w v)) := fun v =>
    (rrkp_coef_cont (hX.2.1.1 v).2.2.1 (X.w v)).measurable
  have hp : Measurable (phOf X.I X.σ X.w) := by
    unfold phOf
    refine measurable_const.mul (continuous_star.measurable.comp ?_)
    exact Finset.measurable_prod _ fun v _ => (hc v).comp (measurable_pi_apply v)
  unfold CData.φ phe
  exact (hp.comp measurable_fst).mul (he.comp measurable_snd)
end Formalism.MainNotions.LeviCoordinates
