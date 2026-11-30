-- Prove2me | solution 1 for Formalism.MainNotions.PDVN.keyUpper_of_twoSided
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:41:05.007934+00:00
-- url     : https://prove2.me/submissions/fb68984c-bc45-43c6-90ac-93ca78742faf

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_76.hex_69.Def_Formalism_SharpRestriction_Divisibility_CartierLocalBounds
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVN
variable (D : Formalism.BasicNotions.D7)
attribute [instance] PtTie.acgHA PtTie.modHA PtTie.acgLA PtTie.modLA
variable {D}
namespace Formalism.MainNotions.PDVN
theorem _root_.solution (X : Formalism.MainNotions.ExistsIdealDenominator.Geo D) (h : KeyTwoSidedBound X) : KeyUpperBound X :=
  fun i j => let ⟨C, hC⟩ := h i j; ⟨C, fun y => (hC y).2⟩
end Formalism.MainNotions.PDVN
