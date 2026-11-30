-- Prove2me | Theorems.hex_23.hex_85.Thm_GlobalTheory_SignedHC_GridData_entries_parD
-- name    : GlobalTheory.SignedHC.GridData.entries_parD
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:43:44.293173+00:00
-- url     : https://prove2.me/theorems/23857d66-46cb-42b4-91e6-0749b23c3a6e
-- title:
--   Grid Data: entries par D
-- statement:
--   The Grid Data construction uses the entries par D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L892-L895
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L892-L895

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

theorem GlobalTheory.SignedHC.GridData.entries_parD (i j : ℕ) : entries (G.parD i j) =
    G.cloud ∪ G.lows ∪ (Icc 1 j).biUnion G.blockM ∪ (Icc (G.m - i + 1) G.m).biUnion G.blockC := by sorry
