-- Prove2me | Theorems.hex_40.hex_35.Thm_OpenProblems_QEDM094_claim
-- name    : OpenProblems.QEDM094.claim
-- status  : Proved
-- author  : @floration
-- created : 2026-11-28T10:52:23.133233+00:00
-- url     : https://prove2.me/theorems/4035334d-14f4-5e47-91bd-b1b43864513a
-- title:
--   Heat with a cosine reaction
-- statement:
--   Let $d\ge1$, $a\in C^\infty(\mathbb R^d)$ be $\mathbb Z^d$-periodic with $\int_{[0,1]^d}a=0$, $a\not\equiv0$. Consider $u_t=\Delta u+a(x)u^p$, $u(\cdot,0)=u_0\in C_c(\mathbb R^d)$, $u_0\ge0$, $u_0\not\equiv0$. Prove: (i) if $1<p\le1+1/d$, every such solution blows up in finite time; (ii) if $p>1+1/d$, solutions with sufficiently small $u_0$ are global. Test case: $d=1$, $p=2$, $a=\cos(2\pi x)$ (equivalently $a=\cos x$ with $2\pi$-periodicity).
-- source:
--   QED open problem QED-M094, https://floration.github.io/QED/#QED-M094

import Mathlib
import Definitions.hex_5f.hex_91.Def_QED_M094

namespace OpenProblems.QEDM094
theorem claim : Claim := by sorry
end OpenProblems.QEDM094
