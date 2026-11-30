-- Prove2me | Theorems.hex_2f.hex_90.Thm_OpenProblems_QEDE212_claim
-- name    : OpenProblems.QEDE212.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T08:51:33.82588+00:00
-- url     : https://prove2.me/theorems/2f90914e-a256-5f89-a2bb-68335126ace6
-- title:
--   Every sextic Salem number has an eventually periodic expansion of 1
-- statement:
--   Let $\beta>1$ be a Salem number of degree $6$ (an algebraic integer with minimal polynomial of degree 6 whose other roots satisfy $|z|\le1$, at least one with $|z|=1$), and $T_\beta(x)=\beta x-\lfloor\beta x\rfloor$ on $[0,1)$. Prove that $\{T_\beta^{\,n}(\beta-\lfloor\beta\rfloor):n\ge0\}$ is finite. (First test case: the root $>1$ of $x^6-3x^5-x^4-7x^3-x^2-3x+1$, whose orbit length exceeds $7.7\times10^{10}$ if finite.)
-- source:
--   QED open problem QED-E212, https://floration.github.io/QED/#QED-E212

import Mathlib
import Definitions.hex_11.hex_95.Def_QED_E212

namespace OpenProblems.QEDE212
theorem claim : Claim := by sorry
end OpenProblems.QEDE212
