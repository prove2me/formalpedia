-- Prove2me | solution 1 for GlobalTheory.SignedHC.Model.unitary_six_two_interlacing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:19:36.77413+00:00
-- url     : https://prove2.me/submissions/b41c119d-7cc5-48f8-a013-3b8fa49ed34b

import Mathlib
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_54.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Foundations_UnitarySixTwoHarishChandraParameter
import Theorems.hex_bf.hex_94.Thm_GlobalTheory_SignedHC_HeInterlace_flip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC GlobalTheory.SignedHC.Model
namespace GlobalTheory.SignedHC.Model
theorem _root_.solution : ncGap grid4.lam = ((9 : ℚ) : WithTop ℚ) ∧ signature grid4.lam = (6, 2) ∧
    signature grid4.parD0 = (5, 2) ∧ HeInterlace grid4.lam grid4.parD0 ∧ ¬ HeInterlace grid4.lam (flip grid4.parD0) ∧
    ¬ HeInterlace grid4.lam (grid4.parD 0 1) ∧ ncGap (grid4.parD 2 3) = ⊤ ∧
    StrictInterlace (grid4.weightX 4) (entries (grid4.parD 4 4)) ∧
    ¬ StrictInterlace (entries (grid4.parD 4 4)) (grid4.weightX 4) := by decide +kernel
end GlobalTheory.SignedHC.Model
