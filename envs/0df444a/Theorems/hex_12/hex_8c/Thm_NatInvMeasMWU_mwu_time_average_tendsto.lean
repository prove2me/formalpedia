-- Prove2me | Theorems.hex_12.hex_8c.Thm_NatInvMeasMWU_mwu_time_average_tendsto
-- name    : NatInvMeasMWU.mwu_time_average_tendsto
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:34:21.528696+00:00
-- url     : https://prove2.me/theorems/128c4530-871c-5696-9f4d-54902ffe8788
-- title:
--   The time-average MWU trajectory converges to the Nash equilibrium $b$
-- statement:
--   Let $a>0$, $b\in(0,1)$ and let $f_{MW}(x)=\dfrac{x}{x+(1-x)e^{a(x-b)}}$ be the MWU map. For every initial state $x\in(0,1)$ the time-average trajectory converges to the interior fixed point $b$ (the Nash equilibrium of the congestion game):
--
--   $$\lim_{m\to\infty}\frac1m\sum_{k=0}^{m-1}f_{MW}^k(x)=b .$$
--
--   This is the hypothesis (3) of Theorem 4.2 for the MWU dynamics. The paper quotes it from [20] in Section 5.2 to deduce Corollaries 5.2 and 5.3.
-- source:
--   Bielawski, Chotibut, Falniowski, Misiurewicz, Piliouras, arXiv:2607.21805v1, Section 5.2, p. 9 (PDF 10), citing [20] = Chotibut, Falniowski, Misiurewicz, Piliouras, Family of chaotic maps from game theory, Dynamical Systems 36(1) (2021) 48-63

import Mathlib
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open Filter Topology

namespace NatInvMeasMWU

theorem mwu_time_average_tendsto (a b : ℝ) (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mwuTraj a b x k) atTop (𝓝 b) := by
  sorry

end NatInvMeasMWU
