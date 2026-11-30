-- Prove2me | Theorems.hex_14.hex_a7.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_sign_of_ncyc
-- name    : PositivityTheory.KB.BlockInvariants.AlternatingWeights.sign_of_ncyc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:25:02.711829+00:00
-- url     : https://prove2.me/theorems/14a79e4c-600d-5263-8b78-414e98fc69ef
-- title:
--   Alternating Weights: sign of ncyc
-- statement:
--   The Alternating Weights construction uses the sign of ncyc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/Weights.lean#L201-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/Weights.lean#L201-L229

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

theorem PositivityTheory.KB.BlockInvariants.AlternatingWeights.sign_of_ncyc {q : ℕ} (σ : Equiv.Perm (Fin q)) (hq : Even q) (h : ncyc σ = 1) :
    Equiv.Perm.sign σ = -1 := by sorry
