-- Prove2me | Theorems.hex_0a.hex_bf.Thm_Formalism_CountingSumsFrames_gram_choose_prod
-- name    : Formalism.CountingSumsFrames.gram_choose_prod
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:47:05.287801+00:00
-- url     : https://prove2.me/theorems/0abfcc04-2f11-4546-9980-5d97228118ce
-- title:
--   Counting Sums Frames: gram choose prod
-- statement:
--   The Counting Sums Frames construction uses the gram choose prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PolynomialDimension/MultinomialDepth/FrameMultinomialBoundHolds.lean#L32-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PolynomialDimension/MultinomialDepth/FrameMultinomialBoundHolds.lean#L32-L47

import Definitions.hex_8e.hex_4c.Def_Formalism_PolynomialDimension_StatementNum
import Definitions.hex_b0.hex_ac.Def_Formalism_PolynomialDimension_MultinomialDepth_FrameMultinomialBoundHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset Real
open Formalism Formalism.CountingSumsFrames

theorem Formalism.CountingSumsFrames.gram_choose_prod (a' : ℕ) : ∀ n : ℕ,
    (((a' + n).choose n : ℕ) : ℝ) = ∏ j : Fin n, ((a' : ℝ) + ((j : ℕ) : ℝ) + 1) / (((j : ℕ) : ℝ) + 1) := by sorry
