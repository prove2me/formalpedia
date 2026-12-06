-- Prove2me | Theorems.hex_48.hex_1f.Thm_GlobalTheory_IndJacBlock_Bwd_lastRows_mul_apply
-- name    : GlobalTheory.IndJacBlock.Bwd.lastRows_mul_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:41:25.911117+00:00
-- url     : https://prove2.me/theorems/481f5554-bf36-599f-8c44-0439aee5532d
-- title:
--   Bwd: last Rows mul apply
-- statement:
--   The Bwd construction uses the last Rows mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetTwistInducedMemFullRankSpace.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetTwistInducedMemFullRankSpace.lean#L20-L27

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_4d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairInducedEquivProd
import Definitions.hex_40.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTwistInducedMemFullRankSpace
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock
noncomputable section
open GlobalTheory GlobalTheory.IndJacBlock GlobalTheory.IndJacBlock.Bwd
open GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.IndTwist
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndJacBlock.Bwd.lastRows_mul_apply {n d : ℕ} (hnd : n ≤ d) (M : Matrix (Fin d) (Fin d) k) (i : Fin n) (j : Fin d) :
    (FullRankCoinv.Y0 k n d * M) i j = M ⟨d - n + i, by omega⟩ j := by sorry
