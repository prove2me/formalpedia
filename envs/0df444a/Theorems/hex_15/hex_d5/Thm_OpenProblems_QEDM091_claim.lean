-- Prove2me | Theorems.hex_15.hex_d5.Thm_OpenProblems_QEDM091_claim
-- name    : OpenProblems.QEDM091.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:51:42.518565+00:00
-- url     : https://prove2.me/theorems/15d5fbee-97b8-48c9-b73b-679cb1522eb5
-- title:
--   Euler with reversed stretching
-- statement:
--   On $\mathbb T^3$ let $\omega:\mathbb T^3\times[0,T)\to\mathbb R^3$ solve $\partial_t\omega+(u\cdot\nabla)\omega=-S\omega$, where $u=\nabla\times(-\Delta)^{-1}(\omega-\langle\omega\rangle)$, $S=\tfrac12(\nabla u+\nabla u^{T})$ and $\langle\omega\rangle$ is the spatial mean. Decide whether every $\omega_0\in C^\infty(\mathbb T^3;\mathbb R^3)$ with $\nabla\cdot\omega_0=0$ generates a global smooth solution. (Unlike Euler, this equation does not preserve $\nabla\cdot\omega=0$; for $t>0$, $\omega$ need not equal $\nabla\times u$. The velocity $u$ is always given by the stated Biot–Savart law, which sees only the divergence-free part of $\omega$, and the question concerns this system as written.)
-- source:
--   QED open problem QED-M091, https://floration.github.io/QED/#QED-M091

import Mathlib
import Definitions.hex_fa.hex_81.Def_QED_M091

namespace OpenProblems.QEDM091
theorem claim : Claim := by sorry
end OpenProblems.QEDM091
