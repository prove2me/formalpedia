-- Prove2me | Theorems.hex_3a.hex_90.Thm_OpenProblems_QEDE176_claim
-- name    : OpenProblems.QEDE176.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:46:44.654704+00:00
-- url     : https://prove2.me/theorems/3a90c93b-93ce-431c-bdc3-93e27910602f
-- title:
--   Block sensitivity below the fourth power of sensitivity
-- statement:
--   For $f:\{0,1\}^n\to\{0,1\}$ and $B\subseteq[n]$ let $x^{B}$ be $x$ with the bits in $B$ flipped. Let $s(f)=\max_x |\{i: f(x)\ne f(x^{\{i\}})\}|$ and $bs(f)=\max_x \max\{k: \exists$ pairwise disjoint nonempty $B_1,\dots,B_k\subseteq[n]$ with $f(x^{B_j})\ne f(x)$ for all $j\}$. Prove that there exist constants $\varepsilon>0$ and $C$ such that $bs(f)\le C\, s(f)^{4-\varepsilon}$ for every $n$ and every $f$.
-- source:
--   QED open problem QED-E176, https://floration.github.io/QED/#QED-E176

import Mathlib
import Definitions.hex_ac.hex_21.Def_QED_E176

namespace OpenProblems.QEDE176
theorem claim : Claim := by sorry
end OpenProblems.QEDE176
