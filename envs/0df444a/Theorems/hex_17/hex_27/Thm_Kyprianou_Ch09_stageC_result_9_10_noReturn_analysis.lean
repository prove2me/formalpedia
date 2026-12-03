-- Prove2me | Theorems.hex_17.hex_27.Thm_Kyprianou_Ch09_stageC_result_9_10_noReturn_analysis
-- name    : Kyprianou.Ch09.stageC_result_9_10_noReturn_analysis
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T00:32:35.309031+00:00
-- url     : https://prove2.me/theorems/1727bdf4-14b1-5840-ba10-7993965e27d9
-- title:
--   No-return from a positive derivative on the positive set (pure real analysis)
-- statement:
--   A pure real-analysis lemma, with no probability content. Let $f : \mathbb{R} \to \mathbb{R}$ be differentiable everywhere with derivative $g$. Suppose that at every nonnegative point where $f$ is positive, the derivative is positive:
--
--   $$t \ge 0, \ f(t) > 0 \ \Longrightarrow\ g(t) > 0.$$
--
--   Then $f$ never falls below a positive value it has taken at a nonnegative point: for all $x \ge 0$ with $f(x) > 0$ and all $y \ge x$,
--
--   $$f(y) \ge f(x).$$
--
--   The proof is a first-crossing argument: if $f(y) < f(x)$, an intermediate level strictly between $f(y)$ and $f(x)$ (chosen positive) is first attained at some $s \in (x, y]$; there $f(s) > 0$ while the left-hand difference quotients at $s$ are nonpositive, forcing $g(s) \le 0$, a contradiction. This is the analytic assembly step that turns the Appell interlacing property into the no-return property in Theorem 9.10 of Kyprianou (2006), Chapter 9.
-- source:
--   Real-analysis assembly lemma for Kyprianou (2006), Chapter 9, Theorem 9.10; first-crossing argument. Published as a reusable child in the WORMHOLE/MDL v1.1 decomposition of Kyprianou.Ch09.stageC_result_9_10_noReturn.

import Mathlib
set_option autoImplicit false
open Filter Topology

namespace Kyprianou.Ch09

theorem stageC_result_9_10_noReturn_analysis :
  ∀ (f g : ℝ → ℝ),
    (∀ t : ℝ, HasDerivAt f (g t) t) →
    (∀ t : ℝ, 0 ≤ t → 0 < f t → 0 < g t) →
    ∀ x : ℝ, 0 ≤ x → 0 < f x →
      ∀ y : ℝ, x ≤ y → f x ≤ f y := by
  sorry

end Kyprianou.Ch09
