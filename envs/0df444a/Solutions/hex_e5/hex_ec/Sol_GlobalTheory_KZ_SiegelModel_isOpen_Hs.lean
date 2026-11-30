-- Prove2me | solution 1 for GlobalTheory.KZ.SiegelModel.isOpen_Hs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:39:16.679861+00:00
-- url     : https://prove2.me/submissions/86c9c6cd-3faf-4f2d-9b4f-9be5289ab75a

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.SiegelModel
open GlobalTheory.Sieg GlobalTheory.Sieg.Model
namespace GlobalTheory.KZ.SiegelModel
theorem _root_.solution : IsOpen Hs :=
  isOpen_lt continuous_const Complex.continuous_im
end GlobalTheory.KZ.SiegelModel
