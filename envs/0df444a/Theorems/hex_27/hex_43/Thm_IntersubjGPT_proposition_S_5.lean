-- Prove2me | Theorems.hex_27.hex_43.Thm_IntersubjGPT_proposition_S_5
-- name    : IntersubjGPT.proposition_S_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:16.670822+00:00
-- url     : https://prove2.me/theorems/2743d30e-02e9-5fb8-9698-7cc8de4fcd56
-- title:
--   Proposition S.5 — the unbiased qubit measurement is (completely) α-intersubjective iff α ≤ |λ|²
-- statement:
--   Let $\lambda\in\mathbb R^3$ with $|\lambda|\le1$ and $A=\big(\tfrac12(I+\lambda\cdot\sigma),\tfrac12(I-\lambda\cdot\sigma)\big)$ on the qubit $\mathbb C^2$. For every $\alpha\in\mathbb R$,
--   $$A\text{ is }\alpha\text{-intersubjective}\iff\alpha\le|\lambda|^2,$$
--   and the same equivalence holds for complete $\alpha$-intersubjectivity.
--
--   **Formalization Note** Quantum effects are bounded operators $0\le b\le 1$ on a complex Hilbert space $H$ in the Loewner order (`qEffects H`); a POVM is a finite family of effects summing to the identity, a PVM a POVM whose elements are orthogonal projections.
--
--   Differences from the source:
--   - reading: an unbiased two-outcome measurement (1/2(I+λ·σ), 1/2(I−λ·σ)) → λ ∈ ℝ³ with Σ λ_i² ≤ 1; reason: |λ| ≤ 1 is exactly the condition for the pair to be a POVM; for |λ| > 1 it is not a measurement and the statement is not about it
--   - encoding: |λ|² → Σ_i λ_i²; reason: the squared Euclidean norm
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Proposition S.5, p. 12

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_3e.hex_1b.Def_IntersubjGPT_Quantum

namespace IntersubjGPT

/-- Proposition S.5 (p. 12). For `λ ∈ ℝ³` with `|λ| ≤ 1`, the unbiased qubit measurement
`A = (½(I + λ·σ), ½(I − λ·σ))` is α-intersubjective, and also completely α-intersubjective, if
and only if `α ≤ |λ|²`. -/
theorem proposition_S_5 (lam : Fin 3 → ℝ) (hlam : ∑ i, lam i ^ 2 ≤ 1) (α : ℝ) :
    (IsAlphaIntersubjective (qEffects Qubit) 1 α (unbiasedTwoOutcome lam) ↔
        α ≤ ∑ i, lam i ^ 2) ∧
      (IsCompletelyAlphaIntersubjective (qEffects Qubit) 1 α (unbiasedTwoOutcome lam) ↔
        α ≤ ∑ i, lam i ^ 2) := by sorry

end IntersubjGPT
