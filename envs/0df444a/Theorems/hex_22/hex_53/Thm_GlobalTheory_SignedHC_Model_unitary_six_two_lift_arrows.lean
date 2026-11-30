-- Prove2me | Theorems.hex_22.hex_53.Thm_GlobalTheory_SignedHC_Model_unitary_six_two_lift_arrows
-- name    : GlobalTheory.SignedHC.Model.unitary_six_two_lift_arrows
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:58:21.606559+00:00
-- url     : https://prove2.me/theorems/22531dfa-ed3d-5613-b5d2-a333676ce584
-- title:
--   Model: unitary six two lift arrows
-- statement:
--   The Model construction uses the unitary six two lift arrows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/UnitarySixTwoHarishChandraParameter.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/UnitarySixTwoHarishChandraParameter.lean#L29-L36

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

theorem GlobalTheory.SignedHC.Model.unitary_six_two_lift_arrows :
    (∀ i ∈ range 4, ∀ j ∈ range 5, grid4.parD (i + 1) j = liftMinus (grid4.cen (4 - i)) 3 (grid4.parD i j) ∧
      FarFrom (grid4.cen (4 - i)) 2 (grid4.parD i j)) ∧
    (∀ i ∈ range 5, ∀ j ∈ range 4, grid4.parD i (j + 1) = liftPlus (-grid4.e (j + 1)) 3 (grid4.parD i j) ∧
      FarFrom (-grid4.e (j + 1)) 3 (grid4.parD i j)) ∧
    (∀ i ∈ range 4, grid4.parPi (i + 1) = liftMinus (grid4.cen (4 - i)) 2 (grid4.parPi i) ∧
      grid4.parPi (i + 1) ≠ liftPlus (grid4.cen (4 - i)) 2 (grid4.parPi i)) ∧
    (∀ j ∈ range 4, grid4.parX (j + 1) = liftPlus (-grid4.e (j + 1)) 4 (grid4.parX j)) := by sorry
