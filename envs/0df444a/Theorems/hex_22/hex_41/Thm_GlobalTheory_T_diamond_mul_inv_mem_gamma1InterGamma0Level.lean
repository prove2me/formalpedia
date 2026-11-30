-- Prove2me | Theorems.hex_22.hex_41.Thm_GlobalTheory_T_diamond_mul_inv_mem_gamma1InterGamma0Level
-- name    : GlobalTheory.T.diamond_mul_inv_mem_gamma1InterGamma0Level
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:17:49.751861+00:00
-- url     : https://prove2.me/theorems/2241fd7d-d3e3-565f-8dca-c15cdecaba0f
-- title:
--   T: diamond mul inv mem gamma1 Inter Gamma0 Level
-- statement:
--   The T construction uses the diamond mul inv mem gamma1 Inter Gamma0 Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondMulInvMemGamma1InterGamma0LevelStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondMulInvMemGamma1InterGamma0LevelStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMulInvMemGamma1InterGamma0Level
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_ef.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMulInvMemGamma1InterGamma0LevelStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.diamond_mul_inv_mem_gamma1InterGamma0Level : ∀ (N l : ℕ) (d : ℤ) (σ τ : SL(2, ℤ)), 0 < N → GlobalTheory.Hk.IsDia N l d σ → GlobalTheory.Hk.IsDia N l d τ → τ * σ⁻¹ ∈ GlobalTheory.Hk.lev N l := by sorry
