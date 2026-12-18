-- Prove2me | Theorems.hex_0e.hex_1f.Thm_WinningLimitAverage_alphaWinningSingletonVanishes
-- name    : WinningLimitAverage.alphaWinningSingletonVanishes
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:42.030764+00:00
-- url     : https://prove2.me/theorems/0e1fd9b4-0bcb-51f9-9e01-6dbb238619fc
-- title:
--   Corollary 3.3 — $\lim_{m\to\infty}f_{\alpha,1}(n,m)=0$ when $\alpha n>1$
-- statement:
--   For any constants $\alpha\in(0,1]$ and $n>1/\alpha$,
--   $$\lim_{m\to\infty}f_{\alpha,1}(n,m)=0.$$
--
--   Differences from the source:
--   - encoding: profiles of n voters over candidates [m]; IC(n,m) draws each ranking i.i.d. uniformly from the m! orders → Profile n m = Fin n → Perm (Fin m) (position maps, 0 = best); icProb = (number of profiles in the event)/(m!)^n; reason: the product of n uniform distributions on Perm(m) is the uniform distribution on the (m!)^n profiles; same instances
-- source:
--   Lin, Qin, Wang, and Xia, Winning in the Limit: Average-Case Committee Selection with Many Candidates, arXiv:2602.04815v1, Corollary 3.3, printed p. 13, PDF 14

import Mathlib
import Definitions.hex_78.hex_b3.Def_WinningLimitAverage_ImpartialCulture

namespace WinningLimitAverage

open Filter Topology

/-- **Corollary 3.3** (arXiv:2602.04815v1, printed p. 13, PDF 14). For any constants `α ∈ (0, 1]`
and `n > 1/α`, `lim_{m→∞} f_{α,1}(n, m) = 0`. -/
theorem alphaWinningSingletonVanishes (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ)
    (hn : 1 / α < n) :
    Tendsto (fun m : ℕ => winningProb α 1 n m) atTop (𝓝 0) := by sorry

end WinningLimitAverage
