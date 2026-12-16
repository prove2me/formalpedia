-- Prove2me | Theorems.hex_20.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_pow_q842
-- name    : OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T01:16:54.477767+00:00
-- url     : https://prove2.me/theorems/20f7ad0c-d1fc-5cf3-b3cc-47a53a066734
-- title:
--   OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842: intermediate lemma from OpenAI, The abc conjecture
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow` of [lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Arith.Scl.Rules`):
--
--   ```lean
--   theorem nat_pow_q842 : ((m ^ n : ℕ):ℝ) = (m : ℝ) ^ n
--   ```
--
--   **Used by.** The proofs of `OAI.NumberTheory.ABC.Effective.Assembly.criterion_of_transport_q842`, `OAI.NumberTheory.ABC.Effective.Assembly.network_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3731_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3733_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3737_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3749_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4026_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4035_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4072_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4074_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4081_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4092_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4093_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1_1652_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_7091_1g1_1638_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_558_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_1931_1_2824_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4102_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4866_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4870_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4892_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4911_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4922_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4929_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4932_q842`, `OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4938_q842` and `OAI.NumberTheory.ABC.Effective.Price.height_gap_q842` of this split import it.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean (declaration OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow)

import Lean
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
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

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

section

section Natural
variable (m n : ℕ)

theorem nat_pow_q842 : ((m ^ n : ℕ):ℝ) = (m : ℝ) ^ n := by
  sorry
end Natural

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

end
