-- Prove2me | Theorems.hex_3a.hex_ff.Thm_GlobalTheory_SignedHC_letter_left
-- name    : GlobalTheory.SignedHC.letter_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:58:50.329785+00:00
-- url     : https://prove2.me/theorems/3aff1cb3-cfb5-5310-9b06-4923d5201ed2
-- title:
--   Signed HC: letter left
-- statement:
--   The Signed HC construction uses the letter left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L548-L550
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L548-L550

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC

theorem GlobalTheory.SignedHC.letter_left {S : SPar} (hS : IsRegular S) (T : SPar) {x : ℚ × Bool} (hx : x ∈ S) :
    letter S T x.1 = if x.2 then .plus else .minus := by sorry
