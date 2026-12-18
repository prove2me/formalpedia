-- Prove2me | Theorems.hex_05.hex_44.Thm_SFTvsICL_proposition_g_7
-- name    : SFTvsICL.proposition_g_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:04.092354+00:00
-- url     : https://prove2.me/theorems/05440679-c03e-50e6-a64b-bd61a2a39632
-- title:
--   Proposition G.7 — √((x − A)² + B) − (x − A) is strictly decreasing on (A, ∞)
-- statement:
--   For $A\in\mathbb R$ and $B>0$, the function $f(x)=\sqrt{(x-A)^2+B}-(x-A)$ is strictly decreasing on $(A,\infty)$.
--
--   Differences from the source:
--   none.
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Proposition G.7, p. 82

import Mathlib

namespace SFTvsICL

open Set

/-- **Proposition G.7** (arXiv:2607.14371v1, p. 82). For `A ∈ ℝ` and `B > 0`,
`f(x) = √((x − A)² + B) − (x − A)` is strictly decreasing on `(A, ∞)`. -/
theorem proposition_g_7 (A B : ℝ) (hB : 0 < B) :
    StrictAntiOn (fun x : ℝ => Real.sqrt ((x - A) ^ 2 + B) - (x - A)) (Ioi A) := by sorry

end SFTvsICL
