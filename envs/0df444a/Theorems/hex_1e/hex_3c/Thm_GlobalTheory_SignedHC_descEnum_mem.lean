-- Prove2me | Theorems.hex_1e.hex_3c.Thm_GlobalTheory_SignedHC_descEnum_mem
-- name    : GlobalTheory.SignedHC.descEnum_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:33:20.395261+00:00
-- url     : https://prove2.me/theorems/1e3cfd93-8c7c-4df1-8226-d9bafd0b0bff
-- title:
--   Signed HC: desc Enum mem
-- statement:
--   The Signed HC construction uses the desc Enum mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L158-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L158-L159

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

theorem GlobalTheory.SignedHC.descEnum_mem {n : ℕ} (E : Finset ℚ) (h : E.card = n) (i : Fin n) : descEnum E h i ∈ E := by sorry
