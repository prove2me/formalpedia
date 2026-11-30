-- Prove2me | Theorems.hex_08.hex_1c.Thm_OpenProblems_QEDE190_claim
-- name    : OpenProblems.QEDE190.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:58:27.449065+00:00
-- url     : https://prove2.me/theorems/081c3d6e-ab55-4794-a3ce-147981472a41
-- title:
--   Conjugacy problem for one-relator groups
-- statement:
--   For $n\ge1$ and $r\in F_n$ (free group on $x_1,\dots,x_n$) let $G_r=F_n/\langle\!\langle r\rangle\!\rangle$ and $\pi:F_n\to G_r$. Decide whether, for every $n$ and every $r\in F_n$, the set $\mathrm{Conj}_r=\{(u,v)\in F_n^2:\exists g\in G_r,\ \pi(u)=g\,\pi(v)\,g^{-1}\}$ is decidable. A solution is either a proof that it is (an algorithm uniform in $(n,r,u,v)$ is a stronger positive answer), or an explicit pair $(n,r)$ for which $\mathrm{Conj}_r$ is undecidable. (Since Baumslag-Solitar-free one-relator groups are hyperbolic, the problem concerns only $r$ for which $G_r$ contains some $BS(p,q)$.)
-- source:
--   QED open problem QED-E190, https://floration.github.io/QED/#QED-E190

import Mathlib
import Definitions.hex_e1.hex_85.Def_QED_E190

namespace OpenProblems.QEDE190
theorem claim : Claim := by sorry
end OpenProblems.QEDE190
