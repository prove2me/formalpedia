-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Params.prime_lo_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:22:11.545632+00:00
-- url     : https://prove2.me/submissions/46dcda46-d673-4d78-b0c5-157e6e68d20a

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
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
import Definitions.hex_7b.hex_fd.Def_OAIQ842AE000
import Theorems.hex_fe.hex_2e.Thm_OAI_NumberTheory_ABC_Effective_Params_H_pos_q842

section
-- module Solutions.OAIQ842AE.ABC_Effective_Params
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

namespace OAI.NumberTheory.ABC.Effective

open Real

namespace Params

variable (P : Params)

/-! ## Positivity -/

/-! ## Master scale for assembly -/

/-! ## Auxiliary primes -/

lemma mem_primes {p : ℕ} :
    p ∈ P.primes ↔ (P.H ^ 50 ≤ p ∧ (p : ℝ) ≤ P.H ^ 100) ∧ p.Prime := by
  rw [primes_def, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le,
    Nat.le_floor_iff (pow_nonneg P.H_pos_q842.le _)]

lemma prime_lo_q842_oai (ℓ : P.primes) : P.H ^ 50 ≤ (ℓ.val : ℝ) :=
  (P.mem_primes.mp ℓ.property).1.1

/-! ## Labels -/

end Params
end OAI.NumberTheory.ABC.Effective
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Params.prime_lo_q842_oai := @OAI.NumberTheory.ABC.Effective.Params.prime_lo_q842_oai
