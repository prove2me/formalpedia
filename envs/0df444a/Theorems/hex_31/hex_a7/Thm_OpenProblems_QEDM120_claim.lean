-- Prove2me | Theorems.hex_31.hex_a7.Thm_OpenProblems_QEDM120_claim
-- name    : OpenProblems.QEDM120.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:56:10.764085+00:00
-- url     : https://prove2.me/theorems/31a7f663-3932-475d-9d52-319edd0612d8
-- title:
--   Superlinear exponent for K_t-intersecting graph families
-- statement:
--   Call $\mathcal F\subseteq 2^{E(K_n)}$ $K_t$-intersecting if for all $G,H\in\mathcal F$ the graph $G\cap H$ contains a copy of $K_t$. Let $\alpha_t=\sup_n\max\{|\mathcal F|\,2^{-\binom n2}:\mathcal F\text{ is }K_t\text{-intersecting on }[n]\}$ and $f(t)=\log_2(1/\alpha_t)$. Prove $f(t)/t\to\infty$. (Known: $f(t)\le\binom t2$; $f(3)=3,f(4)=6,f(5)=10$; Shearer's lemma over a uniformly random partition of $[n]$ into $m$ parts gives $f(t)\ge m\,f(\lceil t/m\rceil)$, hence $f(t)\ge 10\lfloor t/5\rfloor$ and $\lim f(t)/t=\sup_s f(s)/s$. So the claim is equivalent to: for every $C$ there is $s$ with $\alpha_s\le 2^{-Cs}$. Conjectured: $f(t)=\binom t2$.)
-- source:
--   QED open problem QED-M120, https://floration.github.io/QED/#QED-M120

import Mathlib
import Definitions.hex_8c.hex_fc.Def_QED_M120

namespace OpenProblems.QEDM120
theorem claim : Claim := by sorry
end OpenProblems.QEDM120
