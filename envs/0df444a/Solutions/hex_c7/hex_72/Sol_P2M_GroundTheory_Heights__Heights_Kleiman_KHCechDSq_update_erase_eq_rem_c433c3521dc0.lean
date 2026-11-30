-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_update_erase_eq_rem_c433c3521dc0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:40:50.864032+00:00
-- url     : https://prove2.me/submissions/aef6de09-17d1-469f-9662-65ac649124b6

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_49.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDSq
import Theorems.hex_c9.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_rem_same_f9972356b433
import Theorems.hex_0e.hex_59.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_rem_ne_ce3525b63774

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
theorem _root_.solution (I : ∀ k, Finset (ι k)) (k : K) (i : ι k) :
    Function.update I k ((I k).erase i) = rem I ⟨k, i⟩ := by
  funext l
  rcases eq_or_ne l k with rfl | hl
  · rw [Function.update_self, rem_same]
  · rw [Function.update_of_ne hl, rem_ne I i hl]
end GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
