-- Prove2me | Theorems.hex_3e.hex_2e.Thm_FoundationsML_ModelSelection_integral_le_integral_rpow_one_div
-- name    : FoundationsML.ModelSelection.integral_le_integral_rpow_one_div
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:53:44.469231+00:00
-- url     : https://prove2.me/theorems/3e2eb5e2-a9b2-430d-bd7e-35922caa61d5
-- title:
--   Jensen step: $\mathbb E[f]\le\mathbb E[f^s]^{1/s}$ for $f\ge0$, $s\ge1$
-- statement:
--   Jensen's inequality for the power $s\ge1$ (the Jensen step in the proof of Theorem 4.7).
--
--   Let $D_X$ be a probability distribution on a measurable space $X$, let $s\ge1$, and let $f:X\to[0,\infty)$ be such that $f$ and $f^s$ are integrable. Then
--   $$\mathbb E_{x\sim D_X}\big[f(x)\big]\le\Big(\mathbb E_{x\sim D_X}\big[f(x)^s\big]\Big)^{1/s}.$$
--
--   In the proof of Theorem 4.7, this is applied to $f(x)=|2\eta(x)-1|\,1_{h(x)h^*(x)\le0}$, giving
--   $$\mathbb E_{x\sim D_X}\big[|2\eta(x)-1|\,1_{h(x)h^*(x)\le0}\big]\le\mathbb E_{x\sim D_X}\big[|2\eta(x)-1|^s\,1_{h(x)h^*(x)\le0}\big]^{1/s},$$
--   which converts the $s$-th power assumption on $|h^*(x)|$ into a bound on the excess error $R(h)-R^*$.
--
--   **Formalization Note.** Powers are real powers (`rpow`); integrability of $f$ and $f^s$ is assumed explicitly (in the book's application both functions are bounded).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, proof of Theorem 4.7, p. 77, line marked "(Jensen's ineq.)"

import Mathlib

open MeasureTheory Set

namespace FoundationsML.ModelSelection

/-- The Jensen step in the proof of Theorem 4.7 (Mohri, Rostamizadeh & Talwalkar, *Foundations
of Machine Learning*, 2nd ed., 2018, p. 77): for a nonnegative `f` on a probability space and
`s ≥ 1`, `E[f] ≤ E[f^s]^{1/s}`. -/
theorem integral_le_integral_rpow_one_div {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (f : X → ℝ) (s : ℝ) (hs : 1 ≤ s) (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f DX)
    (hfsi : Integrable (fun x => f x ^ s) DX) :
    ∫ x, f x ∂DX ≤ (∫ x, f x ^ s ∂DX) ^ (1 / s) := by sorry

end FoundationsML.ModelSelection
