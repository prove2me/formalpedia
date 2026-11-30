-- Prove2me | Theorems.hex_18.hex_b5.Thm_GlobalTheory_SignedHC_GridData_entries_parPi
-- name    : GlobalTheory.SignedHC.GridData.entries_parPi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:57:56.007289+00:00
-- url     : https://prove2.me/theorems/18b5af8c-40cc-55ca-bdbb-ec3335e43b31
-- title:
--   Grid Data: entries par Pi
-- statement:
--   The Grid Data construction uses the entries par Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L897-L899
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L897-L899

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

theorem GlobalTheory.SignedHC.GridData.entries_parPi (i : ℕ) : entries (G.parPi i) = entries G.lam ∪ (Icc (G.m - i + 1) G.m).biUnion G.blockC' := by sorry
