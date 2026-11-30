-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.TwSide.flat_sgl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:54:35.684184+00:00
-- url     : https://prove2.me/submissions/f302073c-55ab-4541-828f-c50ebe6fff7d

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_67.hex_aa.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTwistedResolutionOfExistenceBoundAndS
import Definitions.hex_ba.hex_13.Def_Development_EtaleCohomology_TateTwists_EtaleTensorHomDescendsAlongTensorPairing
import Definitions.hex_2f.hex_69.Def_Development_EtaleCohomology_TateTwists_TtTwistSidePf
import Theorems.hex_72.hex_09.Thm_LateralTheory_EtaleFoundations_TwSide_flat_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwSide
variable {R : Type} [CommRing R]
open ZeroObject
namespace LateralTheory.EtaleFoundations.TwSide
theorem _root_.solution {F : Shv R} (hF : FlatS F) (t : ℤ) : FlatS ((sgl F).X t) := by
  by_cases ht : t = 0
  · subst ht
    exact (show FlatS (if (0:ℤ) = 0 then F else 0) by rw [if_pos rfl]; exact hF)
  · exact flat_zero (HomologicalComplex.isZero_single_obj_X _ _ _ _ ht)
end LateralTheory.EtaleFoundations.TwSide
