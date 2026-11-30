-- Prove2me | Theorems.hex_2d.hex_73.Thm_OAI_MetricKMedian_FiniteComparison_actual_scalar_bounds_s53
-- name    : OAI.MetricKMedian.FiniteComparison.actual_scalar_bounds_s53
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-31T06:34:23.21797+00:00
-- url     : https://prove2.me/theorems/2d7317f7-5acd-42be-a22c-fab178535058
-- title:
--   OAI.MetricKMedian.FiniteComparison.actual_scalar_bounds_s53: intermediate lemma from OpenAI, The approximation threshold for metric k-median (result family 125)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MetricKMedian.threshold`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The approximation threshold for metric k-median (result family 125)*, OpenAI Math Release, September 24, 2026, result family 125, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.MetricKMedian.FiniteComparison.actual_scalar_bounds` of [lean/OAI/Combinatorics/KMedian/Analysis/FiniteComparison.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/KMedian/Analysis/FiniteComparison.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MetricKMedian.FiniteComparison`, with `open Analytic`):
--
--   ```lean
--   theorem actual_scalar_bounds_s53 {x w : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1)
--       (hw0 : 0 ≤ w) (hw : w ≤ 1-x) :
--       ScalarBounds (P x) (m x) (A x+2*P x*w) (P x*w^2) (Certificates.h (1-x)) (actualB x w)
--   ```
--
--   **Definitions.** The statement is written with `OAI.MetricKMedian.Analytic.A`, `OAI.MetricKMedian.Analytic.P` and `OAI.MetricKMedian.Analytic.m` (definitions bundle `OAIQ053K000` of this split); `OAI.MetricKMedian.Certificates.h` (definitions bundle `OAIQ053K002` of this split); `OAI.MetricKMedian.FiniteComparison.ScalarBounds` (definitions bundle `OAIQ053K006` of this split); `OAI.MetricKMedian.FiniteComparison.actualB` (definitions bundle `OAIQ053K018` of this split).
--
--   **Used by.** The proof of `OAI.MetricKMedian.FiniteComparison.finite_comparison_s53` of this split imports it.
-- source:
--   OpenAI, The approximation threshold for metric k-median (result family 125), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 125; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Approximation-Threshold-for-Metric-k-Median-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/KMedian/Analysis/FiniteComparison.lean (declaration OAI.MetricKMedian.FiniteComparison.actual_scalar_bounds)

import Mathlib
import Definitions.hex_7c.hex_54.Def_OAIQ053K018

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section
namespace MetricKMedian.FiniteComparison

open Analytic

theorem actual_scalar_bounds_s53 {x w : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1)
    (hw0 : 0 ≤ w) (hw : w ≤ 1-x) :
    ScalarBounds (P x) (m x) (A x+2*P x*w) (P x*w^2) (Certificates.h (1-x)) (actualB x w) := by
  sorry

end MetricKMedian.FiniteComparison

end
end

end OAI
end
