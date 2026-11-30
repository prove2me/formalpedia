-- Prove2me | Theorems.hex_33.hex_70.Thm_OpenProblems_QEDM138_claim
-- name    : OpenProblems.QEDM138.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:57:10.812635+00:00
-- url     : https://prove2.me/theorems/337079bb-6ea6-426f-b4d6-fba03cc0735e
-- title:
--   Diameter of the three-pile shuffle group
-- statement:
--   For $\sigma\in S_3$ let $g_\sigma\in S_{3n}$ map position $kn+j$ ($k\in\{0,1,2\}$, $0\le j<n$) to $3j+\sigma(k)$, and let $G_{3,3n}=\langle g_\sigma:\sigma\in S_3\rangle$. For $n$ not a power of $3$ (where $G_{3,3n}\supseteq A_{3n}$), let $D(n)$ be the diameter of the (undirected) Cayley graph $\mathrm{Cay}(G_{3,3n},\{g_\sigma^{\pm1}\})$. Counting gives $D(n)=\Omega(n\log n)$. Determine whether $D(n)=O(n\log n)$; failing that, determine the growth exponent $\lim\log D(n)/\log n$ (in particular, prove $D(n)\le n^{C}$ for an absolute $C$). Board target (the Lean Claim): $D(n)=O(n\log n)$; a polynomial bound $D(n)\le n^C$ is a secondary milestone.
-- source:
--   QED open problem QED-M138, https://floration.github.io/QED/#QED-M138

import Mathlib
import Definitions.hex_1b.hex_8d.Def_QED_M138

namespace OpenProblems.QEDM138
theorem claim : Claim := by sorry
end OpenProblems.QEDM138
