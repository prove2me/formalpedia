-- Prove2me | Theorems.hex_42.hex_f0.Thm_UniformKIV_bounded_bernstein_tail
-- name    : UniformKIV.bounded_bernstein_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:07:01.704913+00:00
-- url     : https://prove2.me/theorems/42f09e27-6410-5699-ba28-b35a4d736d32
-- title:
--   Bernstein tail for normalized bounded sums in a Hilbert space (Lemma B.4)
-- statement:
--   Let $H$ be a separable real Hilbert space and let $\xi_1,\dots,\xi_n$ ($n\ge1$) be i.i.d. random elements of $H$ with law $\rho$, mean zero, $\|\xi_i\|\le a$ almost surely and $E\|\xi_i\|^2\le\sigma^2$, where $\sigma\ge0$. Then for every $\eta\in(0,1]$, with probability at least $1-\eta$,
--
--   $$\Big\|\frac1{\sqrt n}\sum_{i=1}^n\xi_i\Big\|_H\ \le\ 3\sigma\sqrt{\log(2/\eta)}+\frac{4a\log(2/\eta)}{\sqrt n}.$$
--
--   This is the tail bound of Lemma B.4 of Singh and Vijaykumar, applied there to $\xi_i=(I-\Pi_m)U_i$ with $\sigma^2=\sigma^2(m)$; it controls the part of the normalized sum that the finite-dimensional coupling does not see.
--
--   **Formalization Note.** The constants differ slightly from the source ($2\sigma\sqrt{\log(2/\eta)}\vee4a\log(2/\eta)/\sqrt n$), which uses a Pinelis-type Bernstein inequality; the version here follows from Bernstein's inequality in Hilbert spaces as stated in Steinwart and Christmann, Theorem 6.14.
-- source:
--   Singh and Vijaykumar, Kernel ridge regression inference, arXiv:2302.06578v1, https://arxiv.org/abs/2302.06578v1, Lemma B.4 (Tail bound: Bounded, p. 27); Steinwart and Christmann, Support Vector Machines (2008), Theorem 6.14, p. 216.

import Mathlib

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory

theorem UniformKIV.bounded_bernstein_tail {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (ρ : Measure H) [IsProbabilityMeasure ρ] (a σ : ℝ) (hσ : 0 ≤ σ)
    (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a) (hmean : ∫ x, x ∂ρ = 0) (hvar : ∫ x, ‖x‖ ^ 2 ∂ρ ≤ σ ^ 2)
    (n : ℕ) (hn : 1 ≤ n) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (Measure.pi (fun _ : Fin n => ρ)
      {u | 3 * σ * Real.sqrt (Real.log (2 / η)) + 4 * a * Real.log (2 / η) / Real.sqrt n <
        ‖(Real.sqrt n)⁻¹ • ∑ i, u i‖}).toReal ≤ η := by sorry
