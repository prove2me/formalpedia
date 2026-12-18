-- Prove2me | Theorems.hex_37.hex_05.Thm_SFTvsICL_proposition_g_4
-- name    : SFTvsICL.proposition_g_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:03.043998+00:00
-- url     : https://prove2.me/theorems/3705a62f-5aff-5154-aa3d-e510cc7d6f88
-- title:
--   Proposition G.4 — (A − x + Bx)²/(AB²x) is strictly decreasing for 0 < B < 2 with minimum 1 at x = A
-- statement:
--   Let $A>0$ and $0<B<2$, and let $f(x)=(A-x+Bx)^2/(AB^2x)$. Then $f$ is strictly decreasing on $(0,A]$ and attains its minimal value $f(A)=1$ at $x=A$.
--
--   Differences from the source:
--   - reading: f on 0 < x < A, 'strictly decreasing and achieves its minimal value f(A) = 1 at x = A' → f strictly decreasing on (0, A], f(A) = 1, and A minimizes f on (0, A]; reason: the statement evaluates f at x = A, so the domain includes A; the proof covers [0, A]
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Proposition G.4, p. 77

import Mathlib

namespace SFTvsICL

open Set

/-- **Proposition G.4** (arXiv:2607.14371v1, pp. 77–78). For `A > 0` and `0 < B < 2`, the function
`f(x) = (A − x + Bx)²/(AB²x)` is strictly decreasing on `0 < x ≤ A` and attains its minimal value
`f(A) = 1` at `x = A`. -/
theorem proposition_g_4 (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (hB2 : B < 2) :
    let f : ℝ → ℝ := fun x => (A - x + B * x) ^ 2 / (A * B ^ 2 * x)
    StrictAntiOn f (Ioc 0 A) ∧ f A = 1 ∧ IsMinOn f (Ioc 0 A) A := by sorry

end SFTvsICL
