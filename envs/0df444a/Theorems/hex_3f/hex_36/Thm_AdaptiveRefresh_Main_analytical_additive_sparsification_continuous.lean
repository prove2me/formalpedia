-- Prove2me | Theorems.hex_3f.hex_36.Thm_AdaptiveRefresh_Main_analytical_additive_sparsification_continuous
-- name    : AdaptiveRefresh.Main.analytical_additive_sparsification_continuous
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-09T23:36:22.880737+00:00
-- url     : https://prove2.me/theorems/3f367d29-d03b-5624-aac4-d3ddd172c0cc
-- title:
--   Analytical support, accuracy, and size for Theorem 4.1
-- statement:
--   In the connected, unclipped sampling regime of Theorem 4.1, let m upper-bound the initial edge count. On the same event of probability at least $1-|G_0|^{-9}$, the fast analytical run terminates within $8|G_0|^2$ steps and every completed output is a nonnegative reweighted subgraph with Laplacian error at most $\eta\Delta$. Its edge count is at most $10^4 n (1+\log(\max(2,m)))^2\eta^{-2}$.
-- source:
--   Maximilian Probst Gutenberg, Yu-Cheng Yeh, Gernot Zöcklein, STOC 2027 submission #894 (October 2026), Theorem 4.1, printed p. 6 (PDF p. 7). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/894.pdf

import Mathlib
import Definitions.hex_d2.hex_d6.Def_AdaptiveRefresh_Main_RefreshProcess
import Definitions.hex_c5.hex_e8.Def_AdaptiveRefresh_Main_ContinuousTapeLaw

set_option autoImplicit false
open MeasureTheory

namespace AdaptiveRefresh.Main

theorem analytical_additive_sparsification_continuous (n m : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (hm : G.length ≤ m)
    (S : Strategy) (hS : Measurable S) :
    ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 9) ≤ continuousTapeLaw {ω |
      (refreshRun n G η t false S ω (8 * G.length ^ 2)).stopped = true ∧
      ∀ i : ℕ, let s := refreshRun n G η t false S ω i
        Completed η (initialMaxDegree n G) false s →
        ReweightedSubgraph n s.live s.H ∧
        opNorm (laplacian n s.H - laplacian n s.live) ≤ η * initialMaxDegree n G ∧
        (s.H.length : ℝ) ≤ (10 ^ 4 : ℝ) * n * logCapacity m ^ 2 * η⁻¹ ^ 2} := by sorry

end AdaptiveRefresh.Main
