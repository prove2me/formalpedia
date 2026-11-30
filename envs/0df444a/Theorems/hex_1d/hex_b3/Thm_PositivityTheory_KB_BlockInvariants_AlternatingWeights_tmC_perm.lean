-- Prove2me | Theorems.hex_1d.hex_b3.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_tmC_perm
-- name    : PositivityTheory.KB.BlockInvariants.AlternatingWeights.tmC_perm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:25:05.123728+00:00
-- url     : https://prove2.me/theorems/1db3a3b3-62f3-5fd5-ba6c-3d1302dd2ae4
-- title:
--   Alternating Weights: tm C perm
-- statement:
--   The Alternating Weights construction uses the tm C perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/Weights.lean#L185-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/Weights.lean#L185-L199

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Kronecker
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.AlternatingWeights
variable {L : Type} [Field L] [NumberField L]

theorem PositivityTheory.KB.BlockInvariants.AlternatingWeights.tmC_perm {N q : ℕ} (σ : Equiv.Perm (Fin q)) (w : Fin q → InfinitePlace L) (Y : Fin q → HS L N) :
    tmC σ w (Y ∘ σ) = tmC σ w Y := by sorry
