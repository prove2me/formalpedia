-- Prove2me | Theorems.hex_17.hex_c5.Thm_Kyprianou_Ch10_Levy_isLevyMeasure_map_neg
-- name    : Kyprianou.Ch10.Levy.isLevyMeasure_map_neg
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T04:40:24.147456+00:00
-- url     : https://prove2.me/theorems/17c55142-2b2b-5402-941c-8d4712be3a22
-- title:
--   A Levy measure stays a Levy measure under sign reversal
-- statement:
--   Let $\nu$ be a L\u00e9vy measure on $\mathbb{R}$, i.e. $\nu\{0\} = 0$ and $\int \min(1, x^2)\,d\nu < \infty$. Then its mirror $\nu^{-} = \nu \circ (x \mapsto -x)^{-1}$, the pushforward under negation, is again a L\u00e9vy measure. The atom at zero is preserved because negation fixes $0$, and the integrability condition is preserved because $\min(1, (-x)^2) = \min(1, x^2)$. This is the short measure-theoretic step that discharges the mirrored L\u00e9vy-measure hypothesis in the sign-mirror (F1) step of the L\u00e9vy--Khintchine existence theorem for spectrally positive L\u00e9vy processes in Kyprianou Chapter 10.
--
--   **Formalization Note** $\nu^{-}$ is `\nu.map Neg.neg`; `IsLevyMeasure` is `ProbabilityTheory.IsLevyMeasure`.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes with Applications, Chapter 10; Ch10 Build 5 scope (SCOPE.md Block F, F1), Levy-Khintchine existence.

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Levy.isLevyMeasure_map_neg
    (ν : Measure ℝ) (hν : ProbabilityTheory.IsLevyMeasure ν) :
    ProbabilityTheory.IsLevyMeasure (ν.map Neg.neg) := by
  sorry
