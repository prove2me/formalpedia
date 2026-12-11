-- Prove2me | Theorems.hex_03.hex_7a.Thm_StableMatchingBounds_logApprox_bounds
-- name    : StableMatchingBounds.logApprox_bounds
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:29:01.25256+00:00
-- url     : https://prove2.me/theorems/037a2ac2-728f-5ee9-b108-f984d88f9573
-- title:
--   Rational lower and upper enclosures for the logarithm
-- statement:
--   For every rational $z>1$ and natural truncation length $p$, the formal rational enclosures satisfy
--
--   $$
--   \operatorname{logApproxLower}(p,z)<\log z<\operatorname{logApproxUpper}(p,z).
--   $$
--
--   The comparisons are in the reals. **Formalization Note.** Lemma B.4 gives real-variable enclosures at positive truncation lengths. The Lean declaration uses rational arguments and also allows $p=0$.
-- source:
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Numerics/LogApproximation.lean#L19-L98
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.
--   Paper: Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda, A Sub-3ⁿ Upper Bound on the Number of Stable Matchings, arXiv:2611.06604v1. Lemma B.4 (rational-input formulation allowing zero truncation), PDF page 52, https://arxiv.org/pdf/2611.06604v1#page=52

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_ff.hex_1b.Def_StableMatchingBounds_Numerics_LogApproximation

open StableMatchingBounds

theorem StableMatchingBounds.logApprox_bounds (p : ℕ) (z : ℚ) (hz : 1 < z) :
    (logApproxLower p z : ℝ) < Real.log (z : ℝ) ∧
      Real.log (z : ℝ) < (logApproxUpper p z : ℝ) := by sorry
