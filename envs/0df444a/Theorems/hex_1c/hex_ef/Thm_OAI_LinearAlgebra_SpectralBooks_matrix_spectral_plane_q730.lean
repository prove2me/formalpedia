-- Prove2me | Theorems.hex_1c.hex_ef.Thm_OAI_LinearAlgebra_SpectralBooks_matrix_spectral_plane_q730
-- name    : OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane_q730
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-04T09:09:45.734483+00:00
-- url     : https://prove2.me/theorems/1cefd8e5-8cb4-5c87-9288-cd7857d01707
-- title:
--   Spectral plane: one placement-price system on the Euclidean plane with jointly convex prices, over every field
-- statement:
--   The Fourier paper's cited input, in the form its Lean proof of the batched lower bound applies. The paper (p. 6): "**Theorem 2.1** (Spectral plane and copying). *Over an algebraically closed field $k$ of any characteristic there is an assignment of a real price $H(T;\mathbf{x})$ to each nonzero tensor $T$ with legs at any finite list of positions $\mathbf{x}$ in the Euclidean plane.*" Its property 3 reads: "*The price of a fixed tensor is jointly convex and positively homogeneous in its positions and invariant under simultaneous translation.*"
--
--   **The statement.** For every field $F$ there is a system $P$ of placement prices over $F$ on the Euclidean plane $\mathbb{R}^2$ (a `SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))`) such that for every finite index type $I$ and every tensor $T$ over $F$ with legs indexed by $I$ (a `SiteTensor.Raw I F`: a finite type of coordinates per leg and an array of coefficients), the price $\mathbf{x} \mapsto P.\mathrm{price}(T, \mathbf{x})$ is a convex function of the positions $\mathbf{x} : I \to \mathbb{R}^2$ on all of $(\mathbb{R}^2)^I$.
--
--   A placement-price system assigns a real price to every tensor $T$ and placement $\mathbf{x}$ of its legs, and its definition requires: the zero tensor costs $0$; a tensor with all legs at one point costs $0$; grouping legs by a map $\sigma$ and placing the groups agrees with placing the legs at the composite positions; the two-leg diagonal wire of dimension $2$ at $\mathbf{x}$ costs the distance between its two ends; moving the legs changes the price by at most $\sum_i |x_i - y_i| \log_2(\dim \text{leg } i)$; the distance between any two legs is at most the price of the binary diagonal on all legs; and for an injective placement of at least two legs there is a normalized point $\varphi$ of the asymptotic spectrum of tensors on $I$ with $P.\mathrm{price}(T,\mathbf{x}) = P.\mathrm{price}(D,\mathbf{x}) \cdot \log_2 \varphi(T)$ for every nonzero $T$, where $D$ is the binary diagonal.
--
--   **Formalization note.** The statement is OpenAI's, verbatim. It asks for the price system over every field $F$, not only an algebraically closed one, and records of property 3 only the joint convexity; the remaining properties of Theorem 2.1 that the lower bound uses are fields of the price system.
--
--   **Why this copy.** It replaces `OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane` (1a813a8c), the same statement over the bundle `Def_OAIQ556S000`, which could not be imported together with the definitions of the sunflower split. This copy is stated over `Def_OAIQ730F000`, which builds on the sunflower bundles, so it is the same statement as `OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane_q682` (7612b1dc) over the same definitions, and its proof is that theorem applied to $F$. It becomes Proved when that theorem is, that is, when OpenAI's border-VNP bound `OAI.Computability.BorderVNP.ProvedStretch.profile` (98b8055c) is. The carved proof of `OAI.LinearAlgebra.FiniteFourier.batchedFourierComplexity` imports this statement.
-- source:
--   OpenAI, The logarithmic exponent of finite Fourier transforms (result families 130 and 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf; Apache License 2.0), Theorem 2.1, p. 6, citing OpenAI, Euclidean geometry in the asymptotic spectrum of tensors, OpenAI Math Release preprint, November 24, 2026, Theorem 1.1 and Section 2; Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean (declaration OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane)

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Sum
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
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Monoid
import Definitions.hex_5b.hex_77.Def_OAIQ730F000

section

attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype _root_.OAI.LinearAlgebra.FiniteFourier.listLegFintype _root_.OAI.LinearAlgebra.FiniteFourier.pairLegFintype _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p0 _root_.OAI.LinearAlgebra.SpectralBooks.instNontrivialSumQ556_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

theorem matrix_spectral_plane_q730 (F : Type*) [Field F] :
    ∃ P : SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2)),
      ∀ {I : Type} [Fintype I] (T : SiteTensor.Raw.{0} I F), ConvexOn ℝ Set.univ (P.price T) := by
  sorry

end SpectralBooks
end LinearAlgebra
end OAI
end
