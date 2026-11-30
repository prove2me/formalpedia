-- Prove2me | Theorems.hex_2b.hex_5c.Thm_GlobalTheory_SignedHC_isRegular_iff_card
-- name    : GlobalTheory.SignedHC.isRegular_iff_card
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:12:58.531595+00:00
-- url     : https://prove2.me/theorems/2b5c9e47-e16c-571d-9ab9-13bb74ae6450
-- title:
--   Signed HC: is Regular iff card
-- statement:
--   The Signed HC construction uses the is Regular iff card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L114-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L114-L115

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

theorem GlobalTheory.SignedHC.isRegular_iff_card {S : SPar} : IsRegular S ↔ (entries S).card = S.card := by sorry
