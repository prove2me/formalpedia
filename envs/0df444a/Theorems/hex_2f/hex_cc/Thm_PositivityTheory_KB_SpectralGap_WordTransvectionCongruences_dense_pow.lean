-- Prove2me | Theorems.hex_2f.hex_cc.Thm_PositivityTheory_KB_SpectralGap_WordTransvectionCongruences_dense_pow
-- name    : PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.dense_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:20.255787+00:00
-- url     : https://prove2.me/theorems/2fcc0bfa-7c14-4d55-8c4a-c9c600c03b04
-- title:
--   Word Transvection Congruences: dense pow
-- statement:
--   The Word Transvection Congruences construction uses the dense pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PDensM.lean#L77-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PDensM.lean#L77-L112

import Mathlib
import Definitions.hex_18.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDensM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace

theorem PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.dense_pow {L : Type*} [Field L] [NumberField L] [IsTotallyComplex L] (π : 𝓞 L)
    (hπ : ¬ IsUnit π) (h0 : π ≠ 0) :
    Dense {z : InfinitePlace L → ℂ | ∃ t : 𝓞 L, ∃ k : ℕ,
      z = fun w => w.embedding ((t : L) / (π : L) ^ k)} := by sorry
