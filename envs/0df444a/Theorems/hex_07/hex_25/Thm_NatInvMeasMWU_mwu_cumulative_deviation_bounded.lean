-- Prove2me | Theorems.hex_07.hex_25.Thm_NatInvMeasMWU_mwu_cumulative_deviation_bounded
-- name    : NatInvMeasMWU.mwu_cumulative_deviation_bounded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:34:21.438612+00:00
-- url     : https://prove2.me/theorems/072566a2-4f33-5c0e-b689-23c30006f708
-- title:
--   MWU trajectories stay in $(0,1)$ and have bounded cumulative deviation from the Nash equilibrium
-- statement:
--   Let $a>0$, $b\in(0,1)$ and let $f_{MW}(x)=\dfrac{x}{x+(1-x)e^{a(x-b)}}$ be the MWU map. For an initial state $x_1=x\in(0,1)$ let $x_{n+1}=f_{MW}(x_n)$. Then:
--
--   1. every $x_n$ lies in $(0,1)$;
--   2. the cumulative deviation from the interior fixed point (Nash equilibrium) $b$ is bounded: there is a constant $C$ (depending on $a,b,x$) such that for all $T\ge0$
--
--   $$\Bigl|\sum_{n=1}^{T}(x_n-b)\Bigr|\le C .$$
--
--   This is the quantitative form of the fact, quoted in Section 5.2 of the paper from [20], that the time-average trajectory of MWU converges to the Nash equilibrium $b$ for every $x\in(0,1)$. It is the key input for Corollaries 5.2 and 5.3 and for the regret computation of Section 5.5.2.
--
--   **Formalization Note** `mwuTraj a b x n` is $f_{MW}^n(x)=x_{n+1}$, so the Lean sum over `n ∈ range T` is $\sum_{n=1}^T(x_n-b)$.
-- source:
--   Bielawski, Chotibut, Falniowski, Misiurewicz, Piliouras, arXiv:2607.21805v1, Section 5.2, p. 9 (PDF 10): 'By [20] we know that the time-average trajectory of the MWU dynamics converges to the interior fixed point ... for every starting point x in (0,1)'; [20] = Chotibut, Falniowski, Misiurewicz, Piliouras, Family of chaotic maps from game theory, Dynamical Systems 36(1) (2021) 48-63

import Mathlib
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open Filter Topology

namespace NatInvMeasMWU

theorem mwu_cumulative_deviation_bounded (a b : ℝ) (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (∀ n : ℕ, 0 < mwuTraj a b x n ∧ mwuTraj a b x n < 1) ∧
    ∃ C : ℝ, ∀ T : ℕ, |∑ n ∈ Finset.range T, (mwuTraj a b x n - b)| ≤ C := by sorry

end NatInvMeasMWU
