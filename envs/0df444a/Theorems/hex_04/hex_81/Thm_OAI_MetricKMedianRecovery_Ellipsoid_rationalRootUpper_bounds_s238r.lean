-- Prove2me | Theorems.hex_04.hex_81.Thm_OAI_MetricKMedianRecovery_Ellipsoid_rationalRootUpper_bounds_s238r
-- name    : OAI.MetricKMedianRecovery.Ellipsoid.rationalRootUpper_bounds_s238r
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-11T11:21:50.088245+00:00
-- url     : https://prove2.me/theorems/048116c0-eee5-4657-8643-f970b22384f7
-- title:
--   OAI.MetricKMedianRecovery.Ellipsoid.rationalRootUpper_bounds_s238r: intermediate lemma from OpenAI, Single-Exponential Recovery and Bounded-Price Strictness for Metric k-Median
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MetricKMedianRecovery.global_application`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Single-Exponential Recovery and Bounded-Price Strictness for Metric k-Median*, OpenAI Math Release, September 24, 2026, result family 125, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.MetricKMedianRecovery.Ellipsoid.rationalRootUpper_bounds` of [lean/OAI/Combinatorics/KMedianRecovery/Recovery/RealVector.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/KMedianRecovery/Recovery/RealVector.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MetricKMedianRecovery.Ellipsoid`, with `open Matrix`, `open scoped Matrix`):
--
--   ```lean
--   lemma rationalRootUpper_bounds_s238r (D : ℕ) (hD : 0<D) (q : ℚ) (hq : 0<q) :
--       Real.sqrt (q:ℝ) ≤ (rationalRootUpper D q:ℝ) ∧
--       (rationalRootUpper D q:ℝ) ≤ (1+1/(D:ℝ))*Real.sqrt (q:ℝ)
--   ```
--
--   **Definitions.** The statement is written with `OAI.MetricKMedianRecovery.Ellipsoid.rationalRootUpper` (definitions bundle `Q238L001` of this split).
--
--   **Used by.** The proof of `OAI.MetricKMedianRecovery.Ellipsoid.iterate_contains_s238r` of this split imports it.
-- source:
--   OpenAI, Single-Exponential Recovery and Bounded-Price Strictness for Metric k-Median, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 125; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Single-Exponential-Recovery-and-Bounded-Price-Strictness-for-Metric-k-Median-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/KMedianRecovery/Recovery/RealVector.lean (declaration OAI.MetricKMedianRecovery.Ellipsoid.rationalRootUpper_bounds)

import Mathlib
import Definitions.hex_aa.hex_79.Def_Q238L001

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MetricKMedianRecovery.Ellipsoid

section
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma rationalRootUpper_bounds_s238r (D : ℕ) (hD : 0<D) (q : ℚ) (hq : 0<q) :
    Real.sqrt (q:ℝ) ≤ (rationalRootUpper D q:ℝ) ∧
    (rationalRootUpper D q:ℝ) ≤ (1+1/(D:ℝ))*Real.sqrt (q:ℝ) := by
  sorry

end

open Matrix
open scoped Matrix

end MetricKMedianRecovery.Ellipsoid

end OAI
end
