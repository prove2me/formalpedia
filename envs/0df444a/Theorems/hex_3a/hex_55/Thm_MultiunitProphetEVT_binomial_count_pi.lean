-- Prove2me | Theorems.hex_3a.hex_55.Thm_MultiunitProphetEVT_binomial_count_pi
-- name    : MultiunitProphetEVT.binomial_count_pi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:26:49.922224+00:00
-- url     : https://prove2.me/theorems/3a551433-ac27-5044-ba90-9cfc8faeebac
-- title:
--   Binomial law of the number of i.i.d. observations in a set
-- statement:
--   Let $\mu$ be a probability measure on $\mathbb R$, let $X_1,\dots,X_n$ be i.i.d. with law $\mu$, and let $A\subseteq\mathbb R$ be a Borel set with $p=\mu(A)$. The count
--
--   $$N=\#\{i\le n : X_i\in A\}$$
--
--   has the Binomial$(n,p)$ distribution: for every function $f:\mathbb N\to\mathbb R$,
--
--   $$\mathbb E\big[f(N)\big]=\sum_{m=0}^{n} f(m)\binom nm p^m(1-p)^{n-m}.$$
--
--   In the paper, this is the fact behind the order-statistics representation in the proof of Theorem 6.10. For instance, $X_{n-j+1:n}>u$ if and only if at least $j$ observations exceed $u$, and the number of observations exceeding $u$ is Binomial$(n,\bar F(u))$. Here it is used to write the prophet value $\mu_{n,k}$ as a one-dimensional integral of binomial probabilities.
--
--   **Formalization Note.** The i.i.d. sample is the $n$-fold product measure `Measure.pi (fun _ : Fin n => μ)` on $\mathbb R^n$, and $p$ is `μ.real A`.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Appendix C.9, proof of Theorem 6.10 (PDF pp. 40-41): representation of the order statistics X_{n-r+1:n} of an i.i.d. sample (the event {X_{n-r+1:n} > u} is {at least r observations exceed u}); the binomial law of a count of independent Bernoulli(p) indicators is standard (e.g. Feller, An Introduction to Probability Theory and Its Applications, Vol. I, 3rd ed., Ch. VI.2, the binomial distribution).

import Mathlib

open Classical

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory

/-- **Binomial law of a count of i.i.d. coordinates.** Under the `n`-fold product of a probability
measure `μ` on `ℝ`, the number `N = #{i : X_i ∈ A}` of coordinates in a measurable set `A` is
Binomial`(n, μ(A))`: for every `f : ℕ → ℝ`,
`E[f(N)] = ∑_{m=0}^{n} f(m) C(n,m) μ(A)^m (1 − μ(A))^{n−m}`. -/
theorem binomial_count_pi (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (A : Set ℝ)
    (hA : MeasurableSet A) (f : ℕ → ℝ) :
    ∫ x, f ((Finset.univ.filter (fun i : Fin n => x i ∈ A)).card)
        ∂(Measure.pi fun _ : Fin n => μ) =
      ∑ m ∈ Finset.range (n + 1),
        f m * (n.choose m : ℝ) * (μ.real A) ^ m * (1 - μ.real A) ^ (n - m) := by sorry

end MultiunitProphetEVT
