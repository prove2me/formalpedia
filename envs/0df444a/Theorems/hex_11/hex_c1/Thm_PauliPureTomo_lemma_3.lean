-- Prove2me | Theorems.hex_11.hex_c1.Thm_PauliPureTomo_lemma_3
-- name    : PauliPureTomo.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:51.721853+00:00
-- url     : https://prove2.me/theorems/11c1abf6-bbb2-53df-a32d-537f439538b7
-- title:
--   Lemma 3 — Bernstein for $[0,B]$ random variables
-- statement:
--   Let $B\ge0$ and let $X_1,\dots,X_m$ be independent random variables with $X_i\in[0,B]$ almost surely, $S:=\sum_{i=1}^mX_i$ and $\mu:=\mathbb E[S]$. Then for every $\gamma\ge1$,
--   $$\Pr\big[|S-\mu|>\gamma(\sqrt{B\mu}+B)\big]\le2\exp(-\gamma/2).$$
--
--   Differences from the source:
--   - encoding: independent random variables with values in an interval almost surely → measurable real functions on a probability space, `iIndepFun`, almost-sure bounds; the means are Lebesgue integrals; reason: Lean’s measure-theoretic form of the same objects; bounded measurable functions are integrable, so no integral is a junk value
--   - encoding: $B$ implicitly nonnegative (the interval $[0,B]$) → hypothesis $0\le B$; reason: the interval $[0,B]$ presupposes $B\ge0$; without it the statement is false for $m=0$, $B<0$ (empty sum, the event holds surely, and $2e^{-\gamma/2}<1$ for $\gamma>2\ln2$)
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Lemma 3, p. 6

import Mathlib


set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo

/-- Lemma 3 (Bernstein for `[0,B]` random variables), arXiv:2601.04444v2, p. 6. -/
theorem lemma_3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : ℕ} (X : Fin m → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (B : ℝ) (hB : 0 ≤ B) (hbd : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) B) (γ : ℝ) (hγ : 1 ≤ γ) :
    μ {ω | γ * (Real.sqrt (B * ∫ ω', (∑ i, X i ω') ∂μ) + B) <
        |(∑ i, X i ω) - ∫ ω', (∑ i, X i ω') ∂μ|} ≤
      ENNReal.ofReal (2 * Real.exp (-γ / 2)) := by sorry

end PauliPureTomo
