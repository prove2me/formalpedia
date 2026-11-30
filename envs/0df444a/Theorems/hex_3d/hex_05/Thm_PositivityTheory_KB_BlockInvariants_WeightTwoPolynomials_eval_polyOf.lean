-- Prove2me | Theorems.hex_3d.hex_05.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_eval_polyOf
-- name    : PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.eval_polyOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:57:21.330128+00:00
-- url     : https://prove2.me/theorems/3d05e150-1ee5-5a78-8239-61d14f7d3c4a
-- title:
--   Weight Two Polynomials: eval poly Of
-- statement:
--   The Weight Two Polynomials construction uses the eval poly Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorCommutantSpan.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorCommutantSpan.lean#L33-L40

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_96.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorCommutantSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}
open MvPolynomial

theorem PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.eval_polyOf {K : Type} [Fintype K] [DecidableEq K]
    (φ : Matrix (Fin q → ι) (Fin q → ι) ℂ →ₗ[ℂ] ℂ) (M : K → Matrix ι ι ℂ) (c : K → ℂ) :
    eval c (polyOf φ M) = φ (tp q (∑ k, c k • M k)) := by sorry
