-- Prove2me | Theorems.hex_0a.hex_18.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_tp_mul
-- name    : PositivityTheory.KB.BlockInvariants.ComplexBlocks.tp_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:26:00.275223+00:00
-- url     : https://prove2.me/theorems/0a18f9b0-348e-5754-8c83-b989cbabd43d
-- title:
--   Complex Blocks: tp mul
-- statement:
--   The Complex Blocks construction uses the tp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L23-L27

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open Classical
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants PositivityTheory.KB.BlockInvariants.ComplexBlocks
variable {ι : Type} [Fintype ι] {q : ℕ}

theorem PositivityTheory.KB.BlockInvariants.ComplexBlocks.tp_mul (A B : Matrix ι ι ℂ) : tp q (A * B) = tp q A * tp q B := by sorry
