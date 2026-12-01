-- Prove2me | Theorems.hex_3e.hex_37.Thm_OAI_FourierLLogL_Compress_entropy_compression
-- name    : OAI.FourierLLogL.Compress.entropy_compression
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T00:23:06.174845+00:00
-- url     : https://prove2.me/theorems/3e370716-ebd6-5ce1-bd90-7f0dbdc60582
-- title:
--   Entropy compression, finite form (OpenAI, Fourier convergence in L log L, Lemma 3.1)
-- statement:
--   This is the entropy compression lemma of OpenAI, *Almost-everywhere Fourier convergence in L log L* (OpenAI Math Release, September 23, 2026, result family 75, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0), Lemma 3.1, in the finite form used by OpenAI's Lean development, which is the source of both the statement and the proof. Parameters are explicit powers of two rather than the paper's iterated logarithms.
--
--   **Scales.** For a natural number $j$ put $d = 2^j$ (`height`), $\ell = \lfloor \log_2 (\lfloor \log_2 j\rfloor / 1000)\rfloor$ with integer divisions and logarithms, $\tau = 2^{\ell}$ (`slow`), $T = 2^{\,j - 6\ell}$ with truncated subtraction (`sLen`), and $\Lambda = d \cdot 2^{2^{\tau}}$ (`long`).
--
--   **Statement.** Fix $D \ge 1$. For all sufficiently large $j$ the following holds. Let $A$ be a nonempty finite type, $G$ a finite abelian group, $\Theta$ a finite type, and $\mathrm{tag}: A \to G$ injective. Let $q$ be a probability law on $G$ with all masses positive, and $c: G \to [0,\infty)$ with $c(0)=0$. Let $Q$ be a probability law on $\Theta$ and $\chi_t$, $t\in\Theta$, additive characters of $G$ with values of modulus $1$, such that for all $g$
--   $$e^{-c(g)} = \mathbb E_{t\sim Q}\,\chi_t(g), \qquad -\log q(g) = -\log q(0) + c(g).$$
--   Assume $-\log q(0) \le D d$, and that for every $n \le 2^{2j}$ the set of sums $\mathrm{tag}(a_1)+\dots+\mathrm{tag}(a_n)$ has logarithm of its cardinality at most $d j^2$. Let $F$ satisfy $d/\tau^2 \le F \le D d$, and assume that for every probability law $p$ on $A$, with $x, y$ independent tuples of $T$ independent letters of law $p$,
--   $$\mathbb E \exp\Big(-c\Big(\sum_i \mathrm{tag}(y_i) - \sum_i \mathrm{tag}(x_i)\Big)\Big) \ge e^{-F}.$$
--   Then there are $a \in A$ and a nonempty $S \subseteq A$ with
--   $$\log |A| - \log |S| \le \frac{300000\, D^2 d^2}{F \tau^2},$$
--   such that every probability law $p$ supported on $S$ satisfies
--   $$\mathbb E_{t\sim Q} \exp\Big(-\Lambda\, \mathbb E_{x\sim p}\big(1 - \mathrm{Re}\,\chi_t(\mathrm{tag}(x) - \mathrm{tag}(a))\big)\Big) \ge e^{-350 F}.$$
-- source:
--   OpenAI, Almost-everywhere Fourier convergence in L log L, OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 75; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Almost-everywhere-Fourier-convergence-in-L-log-L-September-23-2026/paper.pdf, Lemma 3.1, p. 6; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/FourierLLogL/Compress/Endpoint.lean (declaration OAI.FourierLLogL.Compress.entropy_compression)

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Separation.CompletelyRegular
import Definitions.hex_16.hex_00.Def_OAIQ535FL000

section

attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Function Filter
open scoped Topology BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Real Law Params

theorem entropy_compression (D : ℝ) (hD : 1 ≤ D) :
    ∀ᶠ j : ℕ in atTop, ∀ (A G Θ : Type)
      (_ : Fintype A) (_ : Fintype G) (_ : Fintype Θ) (_ : Nonempty A)
      (_ : DecidableEq G) (_ : AddCommGroup G)
      (tag : A → G), Injective tag → ∀ (q : Law G), (∀ x, 0 < q x) →
      ∀ (c : G → ℝ), (∀ x, 0 ≤ c x) → c 0=0 →
      ∀ (Q : Law Θ) (χ : Θ → AddChar G ℂ),
        (∀ t x, ‖χ t x‖=1) →
        (∀ g, (↑(exp (-c g)):ℂ)=Q.Cx (fun t => χ t g)) →
        (∀ g, -log (q g) = -log (q 0) + c g) →
        -log (q 0) ≤ D*height j →
        (∀ n : ℕ, n ≤ 2^(2*j) → lnS (Fin n) tag ≤ height j * j^2) →
        ∀ F : ℝ, height j/(slow j:ℝ)^2 ≤ F → F ≤ D*height j →
        (∀ p : Law A, exp (-F) ≤ heatMoment (Fin (sLen j)) p tag c) →
        ∃ (a : A) (s : Finset A), s.Nonempty ∧
          log (Fintype.card A)-log (s.card:ℝ) ≤
            300000*D^2*(height j)^2/(F*(slow j:ℝ)^2) ∧
          small_defects tag χ Q (long j) s a (350*F) := by
  sorry
end FourierLLogL.Compress

end OAI
end
end
