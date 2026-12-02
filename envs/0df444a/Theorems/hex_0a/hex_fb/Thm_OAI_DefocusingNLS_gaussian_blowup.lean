-- Prove2me | Theorems.hex_0a.hex_fb.Thm_OAI_DefocusingNLS_gaussian_blowup
-- name    : OAI.DefocusingNLS.gaussian_blowup
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T22:25:07.29788+00:00
-- url     : https://prove2.me/theorems/0afb26c8-07ef-5e3a-beb5-7f5c2142e00b
-- title:
--   Corollary 1.2 — Positive Gaussian probability of finite-time blowup
-- statement:
--   OpenAI, p. 2: “**Corollary 1.2** (Failure of universal Gaussian global existence). For the fixed power $p$ and index $k$ in Theorem 1.1, and for every $\alpha > k+6$, the initial datum $$u_0^\omega(x) = \sum_{n \in \mathbb Z^{12}} g_n(\omega) \langle n\rangle^{-\alpha} e^{in\cdot x}$$ belongs to $H^k$ almost surely and has positive probability of finite-time blowup.”
--
--   On the same page, just before: “Let $g_n$, $n \in \mathbb Z^d$, be independent standard complex Gaussian variables, and let $\langle n\rangle = (1+|n|^2)^{1/2}$.”
--
--   The statement: for every natural number $p_0$ there are natural numbers $p$ and $k$ with $p_0 \le p$, $p$ odd, $p \ge 3$ and $k > 8$, and a nonempty open set $U$ of `FourierL2` such that every $f \in U$ satisfies `IsClassicalDefocusingFlow` and `HasFiniteTimeSelfSimilarBlowup` with exponent $1/(p-1)$, both with $m = (p-1)/2$, and such that for every real $\alpha > k+6$:
--
--   - for almost every family $g$ under `fourierGaussianLaw` (independent complex Gaussians whose real and imaginary parts have variance $1/2$), the weighted family $\langle n\rangle^{k-\alpha} g_n$ is square summable;
--   - for almost every $g$, the vector `weightedGaussianVector` $k$ $\alpha$ $g$ has Fourier coefficients $\langle n\rangle^{-\alpha} g_n$ for all $n$;
--   - the law `weightedGaussianLaw` $k$ $\alpha$ of that vector gives $U$ positive measure.
--
--   *Formalization note.* The Lean does not refer to a pair $p, k$ fixed by another statement: it asserts, for every lower bound $p_0$, the existence of its own pair with $p \ge p_0$ and of an open blowup set $U$ for which the Gaussian conclusions hold. The corollary's second sentence, beginning “In particular, the following assertion is false”, is not part of this statement. The probability space is the product measure `fourierGaussianLaw` on families $g$, with “standard complex Gaussian” read as $\mathbb E|g_n|^2 = 1$; an element $f$ of `FourierL2` stands for the function with Fourier coefficients $(1+|n|^2)^{-k/2} f_n$, and “belongs to $H^k$ almost surely” is the square summability of the weighted coefficients. Positive probability of finite-time blowup is stated as positive measure of the set $U$, each of whose elements satisfies the two predicates. The Lean does not assert that the solution is unique: the bundle's flow takes at each time of its maximal domain the value of one local solution chosen there. The predicate `HasFiniteTimeSelfSimilarBlowup` states the absence of a continuous $H^k$ extension only as failure of left continuity at $T$, where the flow takes the value $0$ by definition, so that clause says that $u(t)$ does not tend to $0$ in $\ell^2$ as $t \uparrow T$.
-- source:
--   OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus, OpenAI Math Release preprint, September 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Stable-Self-Similar-Blowup-for-a-Supercritical-Defocusing-Schrodinger-Equation-on-the-Torus-September-24-2026/paper.pdf, p. 2, Corollary 1.2; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DefocusingNLS.lean (result family 371), Apache License 2.0

import Definitions.hex_92.hex_98.Def_DefocusingNLSTorus

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate ContDiff

attribute [local instance 2000] instPolynormableSpace
  TopologicalSpace.PseudoMetrizableSpace.regularSpace

namespace OAI.DefocusingNLS

attribute [local irreducible] HasFiniteTimeSelfSimilarBlowup IsClassicalDefocusingFlow
  maximalSobolevInteractionDomain

theorem gaussian_blowup (p₀ : ℕ) :
    ∃ p k : ℕ, p₀ ≤ p ∧ Odd p ∧ 3 ≤ p ∧ ∃ hk : 8 < (k : ℝ),
      ∃ U : Set FourierL2, U.Nonempty ∧ IsOpen U ∧
      (∀ f ∈ U, IsClassicalDefocusingFlow k (by linarith) ((p - 1) / 2) f ∧
        HasFiniteTimeSelfSimilarBlowup k (by linarith) ((p - 1) / 2)
          (1 / ((p : ℝ) - 1)) f) ∧
      ∀ α : ℝ, (k : ℝ) + 6 < α →
        (∀ᵐ g ∂fourierGaussianLaw, Memℓp (weightedGaussianCoefficient k α g) 2) ∧
        (∀ᵐ g ∂fourierGaussianLaw, ∀ n,
          sobolevFourierCoefficient k (weightedGaussianVector k α g) n =
            (1 + ‖n‖ ^ 2) ^ (-α / 2) • g n) ∧
        0 < weightedGaussianLaw k α U := by
  sorry

end OAI.DefocusingNLS
