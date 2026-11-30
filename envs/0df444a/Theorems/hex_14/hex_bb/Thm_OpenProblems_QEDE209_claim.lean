-- Prove2me | Theorems.hex_14.hex_bb.Thm_OpenProblems_QEDE209_claim
-- name    : OpenProblems.QEDE209.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T09:44:49.203297+00:00
-- url     : https://prove2.me/theorems/14bb8693-709e-5735-a6d3-07e1dcc7781a
-- title:
--   Langton's ant builds a highway from every finite start
-- statement:
--   A state is $(S,p,d)$ with $S\subset\mathbb{Z}^2$ finite (the black cells), $p\in\mathbb{Z}^2$ and $d\in\{(1,0),(0,1),(-1,0),(0,-1)\}$. One step: if $p\notin S$, rotate $d$ by $-90^\circ$, otherwise by $+90^\circ$; then set $S\leftarrow S\,\triangle\,\{p\}$ and $p\leftarrow p+d$. Prove that for every initial state with $S_0$ finite there exist $T\ge0$, $P\ge1$ and $v\in\mathbb{Z}^2\setminus\{0\}$ such that $p_{t+P}=p_t+v$ and $d_{t+P}=d_t$ for all $t\ge T$.
-- source:
--   QED open problem QED-E209, https://floration.github.io/QED/#QED-E209

import Mathlib
import Definitions.hex_e9.hex_a8.Def_QED_E209

namespace OpenProblems.QEDE209
theorem claim : Claim := by sorry
end OpenProblems.QEDE209
