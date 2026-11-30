-- Prove2me | Theorems.hex_45.hex_b3.Thm_GlobalTheory_Hk_one_mem_strictPeriods_lev
-- name    : GlobalTheory.Hk.one_mem_strictPeriods_lev
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:08:42.388556+00:00
-- url     : https://prove2.me/theorems/45b3ccf4-ce1b-5a2c-8f68-13c876302a5a
-- title:
--   Hk: one mem strict Periods lev
-- statement:
--   The Hk construction uses the one mem strict Periods lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Gamma1InterGamma0ModularFormHasSumQExpansion.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Gamma1InterGamma0ModularFormHasSumQExpansion.lean#L7-L17

import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_f1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Gamma1InterGamma0ModularFormHasSumQExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.one_mem_strictPeriods_lev (N l : ℕ) :
    (1 : ℝ) ∈ ((lev N l : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by sorry
