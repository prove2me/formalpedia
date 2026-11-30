-- Prove2me | Theorems.hex_34.hex_5b.Thm_GlobalTheory_SignedHC_GridData_entries_discrete_parameter
-- name    : GlobalTheory.SignedHC.GridData.entries_discrete_parameter
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:58:19.27407+00:00
-- url     : https://prove2.me/theorems/345b2023-2d77-5eb0-9496-8a9ae22ad781
-- title:
--   Grid Data: entries discrete parameter
-- statement:
--   The Grid Data construction uses the entries discrete parameter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L889-L890
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L889-L890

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
open GlobalTheory.SignedHC.GridData
variable (G : GridData)
variable {G}
variable (G)

theorem GlobalTheory.SignedHC.GridData.entries_discrete_parameter : entries G.parD0 = G.cloud ∪ G.lows := by sorry
