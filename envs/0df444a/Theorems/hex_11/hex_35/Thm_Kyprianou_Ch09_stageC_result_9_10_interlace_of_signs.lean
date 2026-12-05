-- Prove2me | Theorems.hex_11.hex_35.Thm_Kyprianou_Ch09_stageC_result_9_10_interlace_of_signs
-- name    : Kyprianou.Ch09.stageC_result_9_10_interlace_of_signs
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T06:56:41.871929+00:00
-- url     : https://prove2.me/theorems/11356ed0-e389-5e94-879a-f21912355b7b
-- title:
--   Result 9.10, Tier-1 build L7: interlacing from the Appell signs alone (pure implication)
-- statement:
--   Node L7 of the Tier-1 consumer build behind Theorem 9.10 of Kyprianou (2006), Chapter 9 — a pure implication with no measure data beyond the Appell family itself. If every Appell constant satisfies $(Q_j)(0) \le 0$ ($1 \le j \le n$), then the interlacing implication holds: $(Q_n)(t) > 0$ at some $t \ge 0$ forces $(Q_{n-1})(t) > 0$. The proof is the sign-free tail of the accepted `interlace_ofBernstein` proof transferred verbatim: the single-crossing propagation for the evals (negativity at a point propagates leftwards along $[0,\infty)$, by the ladder and monotonicity on intervals where the derivative keeps its sign) plus the final block. A step audit of the accepted proof showed its entire $\rho$-apparatus existed only to manufacture these signs; with the signs as a hypothesis, nothing else of it is needed. Falsify check: for $Y \equiv c > 0$ the sign hypothesis fails ($\tilde a_2 = c^2/2 > 0$), matching the genuine failure of interlacing there; for $Y \equiv 0$ all signs are $0$ and the implication is trivial.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; Tier-1 consumer build (nodes of DESIGN.md §6) in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10, 2026-12-05.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_interlace_of_signs :
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (n : ℕ) (Q : ℕ → Polynomial ℝ)
    (hn : 1 ≤ n)
    (hQ : B1.AppellPolynomialFamily μ Y n Q)
    (hsign : ∀ j : ℕ, 1 ≤ j → j ≤ n → (Q j).eval 0 ≤ 0),
    ∀ t : ℝ, 0 ≤ t → 0 < (Q n).eval t → 0 < (Q (n - 1)).eval t := by
  sorry

end Kyprianou.Ch09
