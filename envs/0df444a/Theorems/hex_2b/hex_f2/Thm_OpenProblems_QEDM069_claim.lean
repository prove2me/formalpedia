-- Prove2me | Theorems.hex_2b.hex_f2.Thm_OpenProblems_QEDM069_claim
-- name    : OpenProblems.QEDM069.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:49:28.365303+00:00
-- url     : https://prove2.me/theorems/2bf2d445-31db-428e-8d5e-fe9a44943585
-- title:
--   Deciding limit cycles
-- statement:
--   Let $\mathcal L=\{(P,Q)\in\mathbb Q[x,y]^2:\ \dot x=P,\dot y=Q$ has a limit cycle, i.e. a non-constant periodic orbit that has a neighbourhood containing no other periodic orbit$\}$ and $\mathcal P=\{(P,Q):$ the system has a non-constant periodic orbit in $\mathbb R^2\}$, with inputs given by their rational coefficient lists (degree unbounded). (a) Is $\mathcal L$ decidable? (b) Is $\mathcal P$ decidable? (c) Are $\mathcal L,\mathcal P$ or their complements recursively enumerable? (d) Same questions restricted to degree 2. Board target (the Lean Claim): (a), decidability of $\mathcal L$; (b)–(d) are further questions.
-- source:
--   QED open problem QED-M069, https://floration.github.io/QED/#QED-M069

import Mathlib
import Definitions.hex_00.hex_32.Def_QED_M069

namespace OpenProblems.QEDM069
theorem claim : Claim := by sorry
end OpenProblems.QEDM069
