-- Prove2me | Theorems.hex_0e.hex_bc.Thm_OpenProblems_QEDE080_claim
-- name    : OpenProblems.QEDE080.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:53:16.522455+00:00
-- url     : https://prove2.me/theorems/0ebcbc68-3ad6-5afc-8df7-3a8ba8f986e8
-- title:
--   The complex of planar graphs
-- statement:
--   Let $\Pi_n$ be the simplicial complex on vertex set $E(K_n)$ whose faces are edge sets of planar graphs; it is pure of dimension $3n-7$. Known: $\Pi_4$ is a simplex, $\Pi_5=\partial\Delta^9\cong S^8$. For $n=6$ (computed exactly): $\tilde H_*(\Pi_6;\mathbb Q)$ is $\mathbb Q^{15}$ in degree $9=3n-9$ and $0$ elsewhere; $\tilde H_*(\Pi_6;\mathbb F_2)$ is $\mathbb F_2^{15},\mathbb F_2,\mathbb F_2$ in degrees $9,10,11$, so $\tilde H_{10}(\Pi_6;\mathbb Z)$ has $2$-torsion and $\Pi_6$ is not a wedge of spheres. The mod-2 top class is the sum of all triangulations: every face of dimension $3n-8$ of $\Pi_6$ lies in an even number (2 or 4) of facets. Claim: for every $n\ge6$, $\tilde H_i(\Pi_n;\mathbb Q)=0$ for all $i\ne 3n-9$ (concentration only; non-vanishing in degree $3n-9$ is not asserted). Prove or disprove. Further questions (not part of the formal claim): the rank and $S_n$-module structure of $\tilde H_{3n-9}(\Pi_n;\mathbb Q)$; $\tilde H_*(\Pi_n;\mathbb Z)$ in general; is $\tilde H_{3n-7}(\Pi_n;\mathbb F_2)\ne0$ for all $n\ge5$? Is all torsion 2-torsion?
-- source:
--   QED open problem QED-E080, https://floration.github.io/QED/#QED-E080

import Mathlib
import Definitions.hex_3a.hex_30.Def_QED_E080

namespace OpenProblems.QEDE080
theorem claim : Claim := by sorry
end OpenProblems.QEDE080
