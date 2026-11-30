-- Prove2me | Theorems.hex_1c.hex_a4.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_eq_blk
-- name    : PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.eq_blk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:59:02.223581+00:00
-- url     : https://prove2.me/theorems/1ca493ee-3c65-58a5-aae4-4020358659b7
-- title:
--   Weight Two Polynomials: eq blk
-- statement:
--   The Weight Two Polynomials construction uses the eq blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorCommutantSpan.lean#L82-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorCommutantSpan.lean#L82-L89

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
variable {W : Type} [Fintype W] [DecidableEq W] {m q : ℕ}

theorem PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.eq_blk (M : Matrix (Ix W m) (Ix W m) ℂ) (hM : ∀ x y : Ix W m, x.1 ≠ y.1 → M x y = 0) :
    M = blk (fun w a b => M (w, a) (w, b)) := by sorry
