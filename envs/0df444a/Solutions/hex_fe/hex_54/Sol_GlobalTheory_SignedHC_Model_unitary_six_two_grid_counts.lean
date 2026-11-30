-- Prove2me | solution 1 for GlobalTheory.SignedHC.Model.unitary_six_two_grid_counts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:20:22.285751+00:00
-- url     : https://prove2.me/submissions/e7261188-a61a-4704-981f-d9394d669f3f

import Mathlib
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_54.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Foundations_UnitarySixTwoHarishChandraParameter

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
theorem _root_.solution : grid4.NearMid ∧
    (∀ i ∈ range 5, ∀ j ∈ range 5, IsRegular (grid4.parD i j) ∧ (grid4.parD i j).card = grid4.rankD i j ∧
      nMinus (grid4.parD i j) = (4 - j) / 2) ∧
    (∀ i ∈ range 5, IsRegular (grid4.parPi i) ∧ (grid4.parPi i).card = grid4.rankP i ∧
      nMinus (grid4.parPi i) = (4 - i + 1) / 2) ∧
    (∀ j ∈ range 5, (grid4.weightX j).card = grid4.rankX j) := by decide +kernel
end GlobalTheory.SignedHC.Model
