-- Prove2me | Theorems.hex_26.hex_8b.Thm_OAI_DefocusingNLS_gaussian_not_almost_sure_global
-- name    : OAI.DefocusingNLS.gaussian_not_almost_sure_global
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T22:25:30.263743+00:00
-- url     : https://prove2.me/theorems/268b9500-50ab-5ac8-8019-8c154d22e70c
-- title:
--   Corollary 1.2 — Gaussian data are not almost surely global
-- statement:
--   OpenAI, p. 2: “In particular, the following assertion is false: for every energy-supercritical pair $(d,p)$ there is a finite $\alpha_0(d,p)$ such that, for every $\alpha > \alpha_0(d,p)$ and every $$d/2 + 2 < m < \alpha - d/2,$$ the local $H^m$ solution with the Gaussian datum extends almost surely to $C(\mathbb R; H^m(\mathbb T^d))$.”
--
--   The statement: for every natural number $p_0$ there are natural numbers $p$ and $k$ with $p_0 \le p$, $p$ odd, $p \ge 3$ and $k > 8$ such that for every real $\alpha > k+6$ it is not true that for almost every $f$ under `weightedGaussianLaw` $k$ $\alpha$, the law of the vector with coefficients $(1+|n|^2)^{(k-\alpha)/2} g_n$ built from independent complex Gaussians $g_n$, the maximal domain `maximalSobolevInteractionDomain` of the flow of $f$ with nonlinear exponent $(p-1)/2$ is all of $\mathbb R$.
--
--   *Formalization note.* The Lean states the instance of the failure in dimension $d = 12$ at the single Sobolev regularity $k$ (the value $m = k$ of the quoted range), for the powers $p$ it provides. On p. 49 the paper explains why this instance suffices: “Since $8 < k < \alpha - 6$, the exponent $m = k$ lies in the interval in the universal assertion of Corollary 1.2.” and “The fixed pair also satisfies $s_{\rm cr} = 6 - 2/(p-1) > 1$.” The universal assertion quoted above, with its pairs $(d,p)$, thresholds $\alpha_0(d,p)$ and range of $m$, is not itself formalized, and neither is the condition that $(d,p)$ be energy-supercritical. The paper’s “extends almost surely to $C(\mathbb R; H^m(\mathbb T^d))$” is written, for a single datum, as: the maximal domain of the bundle's interaction solution is all of $\mathbb R$, so the failure allowed by the statement may be in either time direction, and it does not assert finite-time blowup. An element $f$ of `FourierL2` stands for the function with Fourier coefficients $(1+|n|^2)^{-k/2} f_n$. The statement does not assert that the Gaussian datum belongs to $H^k$ almost surely, nor that a local solution exists or is unique: the bundle’s flow takes at each time of its maximal domain the value of one local solution chosen there, and a datum with no local solution has empty domain.
-- source:
--   OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus, OpenAI Math Release preprint, September 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Stable-Self-Similar-Blowup-for-a-Supercritical-Defocusing-Schrodinger-Equation-on-the-Torus-September-24-2026/paper.pdf, p. 2, Corollary 1.2, the "In particular" clause; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DefocusingNLS.lean (result family 371), Apache License 2.0

import Definitions.hex_92.hex_98.Def_DefocusingNLSTorus

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate ContDiff

attribute [local instance 2000] instPolynormableSpace
  TopologicalSpace.PseudoMetrizableSpace.regularSpace

namespace OAI.DefocusingNLS

attribute [local irreducible] HasFiniteTimeSelfSimilarBlowup IsClassicalDefocusingFlow
  maximalSobolevInteractionDomain

theorem gaussian_not_almost_sure_global (p₀ : ℕ) :
    ∃ p k : ℕ, p₀ ≤ p ∧ Odd p ∧ 3 ≤ p ∧ ∃ hk : 8 < (k : ℝ),
      ∀ α : ℝ, (k : ℝ) + 6 < α →
        ¬ ∀ᵐ f ∂weightedGaussianLaw k α,
          maximalSobolevInteractionDomain k (by linarith) ((p - 1) / 2) f = univ := by
  sorry

end OAI.DefocusingNLS
