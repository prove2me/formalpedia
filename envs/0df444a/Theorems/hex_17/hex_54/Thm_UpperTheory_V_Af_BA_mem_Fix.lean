-- Prove2me | Theorems.hex_17.hex_54.Thm_UpperTheory_V_Af_BA_mem_Fix
-- name    : UpperTheory.V.Af.BA.mem_Fix
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:03:24.81245+00:00
-- url     : https://prove2.me/theorems/17544d1f-d25f-5ec9-8c38-f1cb260c78e2
-- title:
--   BA: mem Fix
-- statement:
--   The BA construction uses the mem Fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TupleActions/InstMulActionTup.lean#L225-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TupleActions/InstMulActionTup.lean#L225-L225

import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TupleActions_InstMulActionTup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.BA
open UpperTheory.V.Af.CohB
open UpperTheory.V.KT
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
variable {L N}

theorem UpperTheory.V.Af.BA.mem_Fix {σ : 𝓞 L →+* 𝓞 L} {g : Gm L N} : g ∈ Fix N σ ↔ sGm N σ g = g := by sorry
