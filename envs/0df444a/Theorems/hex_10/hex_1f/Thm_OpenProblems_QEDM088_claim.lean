-- Prove2me | Theorems.hex_10.hex_1f.Thm_OpenProblems_QEDM088_claim
-- name    : OpenProblems.QEDM088.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:51:01.033511+00:00
-- url     : https://prove2.me/theorems/101f2cfe-1b32-498a-96ca-728ea877bb1c
-- title:
--   Critical NLS blow-up threshold on the cube surface
-- statement:
--   Let $S$ be the surface of the unit cube with its flat metric, and let $\Delta$ be the Friedrichs extension of the Laplace–Beltrami operator on $C_c^\infty(S\setminus\{\text{vertices}\})$. Let $Q$ be the ground state of $\Delta Q-Q+Q^3=0$ on $\mathbb R^2$, and put $m_*=\tfrac34\|Q\|_{L^2(\mathbb R^2)}^2$. For $iu_t+\Delta u+|u|^2u=0$ on $S$, prove: (i) every $u_0\in H^1(S)$ with $\|u_0\|_2^2<m_*$ gives a global (forward-in-time) $H^1$ solution; (ii) for every $\varepsilon>0$ there is $u_0\in H^1(S)$ with $m_*<\|u_0\|_2^2<m_*+\varepsilon$ whose solution blows up in finite time (its $H^1$ norm is unbounded on its maximal interval $[0,T)$, $T<\infty$). (Stronger, optional: blow-up data exist for every mass $m>m_*$; also decide whether there is blow-up at mass exactly $m_*$.)
-- source:
--   QED open problem QED-M088, https://floration.github.io/QED/#QED-M088

import Mathlib
import Definitions.hex_20.hex_57.Def_QED_M088

namespace OpenProblems.QEDM088
theorem claim : Claim := by sorry
end OpenProblems.QEDM088
