-- Prove2me | Theorems.hex_2f.hex_e6.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_cat_mul
-- name    : PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.cat_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:26:13.543874+00:00
-- url     : https://prove2.me/theorems/2fe609e6-8203-5345-bc17-de8e141055fe
-- title:
--   Norm Trace Lemmas: cat mul
-- statement:
--   The Norm Trace Lemmas construction uses the cat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/CoreSplit.lean#L72-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/CoreSplit.lean#L72-L77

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

theorem PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.cat_mul {Q : Type} [Group Q] {a c n : ℕ} (h : a + c = n) (g : Q) (x : Fin a → Q) (z : Fin c → Q) :
    cat (fun i => g * x i) (fun j => g * z j) n = fun i => g * cat x z n i := by sorry
