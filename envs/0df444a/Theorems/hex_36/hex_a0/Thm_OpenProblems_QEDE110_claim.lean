-- Prove2me | Theorems.hex_36.hex_a0.Thm_OpenProblems_QEDE110_claim
-- name    : OpenProblems.QEDE110.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:51:33.702775+00:00
-- url     : https://prove2.me/theorems/36a05bb5-4c14-4af1-99a7-f9c2478d3af5
-- title:
--   Mass-critical scattering on flat cones
-- statement:
--   For $\alpha>0$ let $\mathcal C_\alpha=(0,\infty)\times(\mathbb R/\alpha\mathbb Z)$ with metric $dr^2+r^2d\theta^2$ and $\Delta$ the Friedrichs extension of the Laplacian on $C_c^\infty(\mathcal C_\alpha)$. Prove that for every $\alpha>0$ and every $u_0\in L^2(\mathcal C_\alpha)$ the solution of $iu_t+\Delta u=|u|^2u$, $u(0)=u_0$, is global with $\|u\|_{L^4_{t,x}(\mathbb R\times\mathcal C_\alpha)}<\infty$, hence scatters in $L^2$. (Known: $\alpha=2\pi/k$, since $\mathcal C_{2\pi/k}=\mathbb R^2/\mathbb Z_k$ and Dodson applies to $\mathbb Z_k$-invariant data. Radial data for any $\alpha$, since the radial equation coincides with the 2D one.)
-- source:
--   QED open problem QED-E110, https://floration.github.io/QED/#QED-E110

import Mathlib
import Definitions.hex_8c.hex_ad.Def_QED_E110

namespace OpenProblems.QEDE110
theorem claim : Claim := by sorry
end OpenProblems.QEDE110
