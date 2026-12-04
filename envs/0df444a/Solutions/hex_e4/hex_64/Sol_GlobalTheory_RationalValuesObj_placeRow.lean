-- Prove2me | solution 1 for GlobalTheory.RationalValuesObj.placeRow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:30:46.772869+00:00
-- url     : https://prove2.me/submissions/f4bc0a96-a815-46d2-91ba-16e6013e5aa7

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_41.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoeffExtRationalFormsValuesField
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtLinearIndependent
import Theorems.hex_85.hex_16.Thm_GlobalTheory_RationalValuesObj_placeEx_of_pins

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.RationalFormValues (IsCoefExt RationalValues RationalValuesAt ValuesIn)
open GlobalTheory.Proof.PlaceExtensionValues
open GlobalTheory GlobalTheory.RationalValuesObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RationalValuesObj
theorem _root_.solution : PlaceRow :=
  fun _ _ _ _ _ _ _ _ _ _ _ R F hL hG hF hM i _ _ _ _ _ hp t _ _ h _ _ _ => placeEx_of_pins R F hL hG hF hM i hp t h
end GlobalTheory.RationalValuesObj
