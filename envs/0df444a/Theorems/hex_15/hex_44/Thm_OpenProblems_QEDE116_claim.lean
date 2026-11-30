-- Prove2me | Theorems.hex_15.hex_44.Thm_OpenProblems_QEDE116_claim
-- name    : OpenProblems.QEDE116.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:50:41.871401+00:00
-- url     : https://prove2.me/theorems/15446caf-3913-4b53-8abc-70e2757b2832
-- title:
--   Square-lattice polygon counts satisfy no polynomial recurrence
-- statement:
--   Let $p_n$ be the number of self-avoiding polygons (unrooted, unoriented closed nearest-neighbour cycles) of perimeter $2n$ on $\mathbb Z^2$, counted modulo translation, so $p_1=0$, $p_2=1,p_3=2,p_4=7$. Prove that there are no $k\ge0$ and polynomials $Q_0,\dots,Q_k\in\mathbb Q[x]$, not all zero, with $\sum_{i=0}^k Q_i(n)\,p_{n+i}=0$ for all $n\ge1$. Equivalently, $P(x)=\sum_n p_nx^n$ is not D-finite.
-- source:
--   QED open problem QED-E116, https://floration.github.io/QED/#QED-E116

import Mathlib
import Definitions.hex_a1.hex_c7.Def_QED_E116

namespace OpenProblems.QEDE116
theorem claim : Claim := by sorry
end OpenProblems.QEDE116
