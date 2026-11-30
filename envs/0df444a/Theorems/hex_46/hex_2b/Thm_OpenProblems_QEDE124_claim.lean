-- Prove2me | Theorems.hex_46.hex_2b.Thm_OpenProblems_QEDE124_claim
-- name    : OpenProblems.QEDE124.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:50:42.415723+00:00
-- url     : https://prove2.me/theorems/462be443-7d81-461c-b0b9-ea346cc9e695
-- title:
--   Separating words below the cube-root barrier
-- statement:
--   For distinct $u,v\in\{0,1\}^n$ let $\mathrm{sep}(u,v)$ be the least number of states of a DFA over $\{0,1\}$ that accepts exactly one of $u,v$, and let $S(n)=\max\{\mathrm{sep}(u,v):u\ne v,\ |u|=|v|=n\}$. Prove that there exist $c<1/3$ and $C>0$ with $S(n)\le C\,n^{c}$ for all $n\ge2$. (Known: $\Omega(\log n)\le S(n)\le O(n^{1/3}\log^{7}n)$; the conjectured truth is $S(n)=O(\log n)$.)
-- source:
--   QED open problem QED-E124, https://floration.github.io/QED/#QED-E124

import Mathlib
import Definitions.hex_c3.hex_9c.Def_QED_E124

namespace OpenProblems.QEDE124
theorem claim : Claim := by sorry
end OpenProblems.QEDE124
