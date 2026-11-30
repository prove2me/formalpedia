-- Prove2me | Theorems.hex_01.hex_47.Thm_P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__Tm_c0b5a9626047
-- name    : P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__Tm_c0b5a9626047
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:25:33.011318+00:00
-- url     : https://prove2.me/theorems/0147c615-f730-4197-a362-56fa3fce7053
-- title:
--   P2 M Positivity Theory KB Block Invariants Complex Blocks f T  Tm c0b5a9626047: P2 M Positivity Theory KB Block Invariants Complex Blocks f T  Tm c0b5a9626047
-- statement:
--   The P2 M Positivity Theory KB Block Invariants Complex Blocks f T  Tm c0b5a9626047 construction uses the P2 M Positivity Theory KB Block Invariants Complex Blocks f T  Tm c0b5a9626047 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L274-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L274-L282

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
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
variable {q : ℕ}

theorem P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__Tm_c0b5a9626047 (f : ContinuousMultilinearMap ℝ (fun _ : Fin q => HS L N) ℝ)
    (B : Fin q → Matrix (Ix (InfinitePlace L) N) (Ix (InfinitePlace L) N) ℂ) :
    fT' (Tm f) B = ∑ κ : Fin q → K L N, (∏ i, lc (κ i) (B i)) * (f (fun i => MH (κ i)) : ℂ) := by sorry

alias «PositivityTheory».«KB».«BlockInvariants».«ComplexBlocks».«fT'_Tm» := P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__Tm_c0b5a9626047
