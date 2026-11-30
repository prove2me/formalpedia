-- Prove2me | Theorems.hex_23.hex_65.Thm_OpenProblems_QEDE189_claim
-- name    : OpenProblems.QEDE189.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:58:26.249084+00:00
-- url     : https://prove2.me/theorems/23651847-380d-4fc7-afca-eadefe2544ac
-- title:
--   Reachability for two-interval piecewise affine maps
-- statement:
--   For $\theta=(a_1,b_1,a_2,b_2,c)\in\mathbb Q^5$ with $0<c<1$ let $f_\theta:[0,1)\to\mathbb R$, $f_\theta(t)=a_1t+b_1$ for $t<c$ and $f_\theta(t)=a_2t+b_2$ for $t\ge c$, and let $\Theta=\{\theta: f_\theta([0,1))\subseteq[0,1)\}$ (a decidable set). Let $\mathrm{Reach}_2=\{(\theta,x,y):\theta\in\Theta,\ x,y\in\mathbb Q\cap[0,1),\ \exists n\ge0\ f_\theta^{\,n}(x)=y\}$. Decide whether $\mathrm{Reach}_2$ is decidable (either answer, with proof, resolves the problem).
-- source:
--   QED open problem QED-E189, https://floration.github.io/QED/#QED-E189

import Mathlib
import Definitions.hex_c4.hex_bb.Def_QED_E189

namespace OpenProblems.QEDE189
theorem claim : Claim := by sorry
end OpenProblems.QEDE189
