-- Prove2me | Theorems.hex_41.hex_73.Thm_OpenProblems_QEDM132_claim
-- name    : OpenProblems.QEDM132.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:57:42.932333+00:00
-- url     : https://prove2.me/theorems/4173b321-b742-4adf-81c4-5b530e259291
-- title:
--   The 4/3 integrality gap of the subtour LP for metric TSP
-- statement:
--   Let $n\ge3$ and let $c:\binom{[n]}{2}\to\mathbb R_{\ge0}$ satisfy $c_{uw}\le c_{uv}+c_{vw}$. Let $x\in\mathbb R_{\ge0}^{\binom{[n]}{2}}$ satisfy $x(\delta(v))=2$ for all $v\in[n]$ and $x(\delta(S))\ge2$ for all $\emptyset\ne S\subsetneq[n]$. Prove that some Hamiltonian cycle $H$ on $[n]$ has $c(H)\le\frac43\sum_e c_ex_e$. (Equivalently: the integrality ratio of the subtour/Held--Karp relaxation of metric TSP equals $4/3$; the lower bound $4/3$ is known.)
-- source:
--   QED open problem QED-M132, https://floration.github.io/QED/#QED-M132

import Mathlib
import Definitions.hex_1d.hex_36.Def_QED_M132

namespace OpenProblems.QEDM132
theorem claim : Claim := by sorry
end OpenProblems.QEDM132
