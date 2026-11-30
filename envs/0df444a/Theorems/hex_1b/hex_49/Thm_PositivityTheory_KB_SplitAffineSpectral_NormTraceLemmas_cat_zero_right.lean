-- Prove2me | Theorems.hex_1b.hex_49.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_cat_zero_right
-- name    : PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.cat_zero_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:26:38.049014+00:00
-- url     : https://prove2.me/theorems/1b491344-29ac-5904-920c-fe98e9aab008
-- title:
--   Norm Trace Lemmas: cat zero right
-- statement:
--   The Norm Trace Lemmas construction uses the cat zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/CoreSplit.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/CoreSplit.lean#L68-L70

import Definitions.hex_4f.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_CoreSteps
import Definitions.hex_98.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_CoreSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas

theorem PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.cat_zero_right {Q : Type} [Group Q] {n : ℕ} (x : Fin n → Q) (z : Fin 0 → Q) : cat x z n = x := by sorry
