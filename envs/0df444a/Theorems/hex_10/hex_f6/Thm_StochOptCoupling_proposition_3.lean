-- Prove2me | Theorems.hex_10.hex_f6.Thm_StochOptCoupling_proposition_3
-- name    : StochOptCoupling.proposition_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:34.296034+00:00
-- url     : https://prove2.me/theorems/10f66efe-80f7-5f93-97c5-196eb2b54421
-- title:
--   Proposition 3 (Exposed Points of Multidimensional FOSD) — exposed points of LSD(µ) are P^f∗µ for continuous f with strict monotone contact and downward staircase-like regions
-- statement:
--   Let $\mu\in\Delta([0,1]^n)$ be mutually absolutely continuous with respect to Lebesgue measure. The following are equivalent:
--
--   (a) $\nu$ is an exposed point of $\operatorname{LSD}(\mu)$.
--   (b) There are a continuous $f$ and a measurable Markov kernel $P^f$ with the following properties. $f$ has a strict monotone contact. $\nu=P^f*\mu$. $P^f(\cdot\mid x)=\delta_x$ for $x\in S$. For $\mu$-a.e. $x\in S^c$, the monotone envelope region $S^c_{z^x}$ is downward staircase-like with an upward-closed $A_{z^x}$ such that $x\in R_{z^x}\setminus A_{z^x}$, and $P^f(\cdot\mid x)=\delta_{\underline x}$ is the unique downward transport of $x$ to the point $\underline x\in T_{z^x}$ with $\underline x\le x$.
--
--   Here $\bar f$ is the monotone envelope of $f$, $S=\{\bar f=f\}$ and $z^x=\bar f(x)$.
--
--   Differences from the source:
--   - reading: C = "the set of nondecreasing functions on ℝⁿ"; f̄(x) = max_{y≤x} f(y) → the bounded usc nondecreasing functions on [0,1]ⁿ; f̄ is their C-envelope; reason: these meet the standing assumptions of Section 2, and for usc f their envelope is the monotone envelope
--   - reading: "downward staircase-like monotone envelope regions S^c_{z^x} for a full-measure set of x ∈ S^c with x ∈ R_{z^x} \ A_{z^x}" → for µ-a.e. x ∉ S, S^c_{z^x} is downward staircase-like with some upward-closed A such that x ∈ R_{z^x} \ A, and P^f(·|x) = δ_{x̲} for x̲ ∈ T_{z^x} with x̲ ≤ x; reason: the same A must define the staircase and the transport; disjointness of the staircase pieces makes x̲ unique
--   - reading: "for a full-measure set of x ∈ S^c" → for µ-a.e. x with x ∉ S; reason: µ and Lebesgue measure have the same null sets
--   - reading: exp(K): exposed points of K ⊆ Δ(X) → ν ∈ K is the unique maximizer of η ↦ ∫ f dη over K for some continuous f; reason: the paper's usage on p. 15; weak-* continuous linear functionals are integrals of continuous functions
--   - encoding: µ mutually absolutely continuous with respect to Lebesgue measure → µ ≪ lebOn X and lebOn X ≪ µ, lebOn X the comap of Lebesgue measure along X ↪ ℝⁿ; reason: lebOn X is Lebesgue measure restricted to X
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Proposition 3, p. 21 (PDF 21)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_26.hex_05.Def_StochOptCoupling_LSDOrbit

open MeasureTheory ProbabilityTheory

namespace StochOptCoupling

/-- **Proposition 3 (Exposed Points of Multidimensional FOSD)** (arXiv:2603.11448v1, Proposition 3,
pp. 21-22). Let `μ ∈ Δ([0,1]ⁿ)` be mutually absolutely continuous with Lebesgue measure. Then `ν` is
an exposed point of `LSD(μ)` iff there is a continuous `f` with a strict monotone contact and a kernel
`P^f` with `ν = P^f ∗ μ`, `P^f(·|x) = δ_x` for `x ∈ S`, and, for `μ`-a.e. `x ∈ S^c`, the monotone
envelope region `S^c_{z^x}` is downward staircase-like with some `A_{z^x}` such that
`x ∈ R_{z^x} \ A_{z^x}`, and `P^f(·|x)` is the unique downward transport of `x`. -/
theorem proposition_3 {n : ℕ} (μ ν : ProbabilityMeasure (unitCube n))
    (hμ : (μ : Measure (unitCube n)) ≪ lebOn (unitCube n))
    (hleb : lebOn (unitCube n) ≪ (μ : Measure (unitCube n))) :
    IsExposedPt (LSD μ) ν ↔
      ∃ f : C(unitCube n, ℝ), HasStrictMonoContact f ∧
        ∃ P : Kernel (unitCube n) (unitCube n), IsMarkovKernel P ∧
          (ν : Measure (unitCube n)) = P ∘ₘ (μ : Measure (unitCube n)) ∧
          (∀ x ∈ lsdContactSet f, P x = Measure.dirac x) ∧
          ∀ᵐ x ∂(μ : Measure (unitCube n)), x ∉ lsdContactSet f → IsDownwardTransport f x (P x) := by sorry

end StochOptCoupling
