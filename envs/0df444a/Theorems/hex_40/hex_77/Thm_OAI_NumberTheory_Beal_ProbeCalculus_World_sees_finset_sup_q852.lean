-- Prove2me | Theorems.hex_40.hex_77.Thm_OAI_NumberTheory_Beal_ProbeCalculus_World_sees_finset_sup_q852
-- name    : OAI.NumberTheory.Beal.ProbeCalculus.World.sees_finset_sup_q852
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-18T02:56:41.777483+00:00
-- url     : https://prove2.me/theorems/40774fc0-8efe-5dac-8ff1-b89cf15ce3b3
-- title:
--   OAI.NumberTheory.Beal.ProbeCalculus.World.sees_finset_sup_q852: intermediate lemma from OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Beal.ProbeCalculus.World.sees_finset_sup` of [lean/OAI/NumberTheory/Beal/ProbeCalculus/ReadingLaws.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/ProbeCalculus/ReadingLaws.lean) at commit d8a83e9, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Beal.ProbeCalculus.World`, with `open OAI.NumberTheory.Beal.Cone Filter`):
--
--   ```lean
--   theorem sees_finset_sup_q852 {κ : Type*} {d : Finset κ} {R : κ → Read L A} :
--       W.Sees (d.sup R) x ↔ W.Assigns A x ∧ ∀ j ∈ d, W.Sees (R j) x
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Beal.Cone.Env` and `OAI.NumberTheory.Beal.ProbeCalculus.Series` (definitions bundle `OAIQ852BL000` of this split); `OAI.NumberTheory.Beal.ProbeCalculus.Read`, `OAI.NumberTheory.Beal.ProbeCalculus.World`, `OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot`, `OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup`, `OAI.NumberTheory.Beal.ProbeCalculus.World.Assigns`, `OAI.NumberTheory.Beal.ProbeCalculus.World.Sees` and `OAI.NumberTheory.Beal.ProbeCalculus.World.Val` (definitions bundle `OAIQ852BL005` of this split).
--
--   **Used by.** The proofs of `OAI.NumberTheory.Beal.Calibration.Taper.thermal_q852`, `OAI.NumberTheory.Beal.Calibration.calibrate_q852`, `OAI.NumberTheory.Beal.Calibration.polar_q852`, `OAI_NumberTheory_Beal_Calibration_sweepUpper_q852`, `OAI.NumberTheory.Beal.NeutralSubstitution.cooled_q852`, `OAI.NumberTheory.Beal.NeutralSubstitution.ec76338_5845_1_436_q852`, `OAI_NumberTheory_Beal_NeutralSubstitution_ec76338_5845_1_438_q852`, `OAI.NumberTheory.Beal.NeutralSubstitution.ec76338_5845_1_443_q852`, `OAI.NumberTheory.Beal.NeutralSubstitution.rule_q852`, `OAI_NumberTheory_Beal_Segre_saturated_q852`, `OAI.NumberTheory.Beal.SpectralBound.source_q852`, `OAI.NumberTheory.Beal.Spectral.inequality_q852`, `OAI.NumberTheory.Beal.Width.of_saturated_q852`, `OAI_NumberTheory_Beal_Width_pricing_q852`, `OAI.NumberTheory.Beal.WindowPrice.sensorFormula_q852`, `OAI_NumberTheory_Beal_bose_q852` and `OAI_NumberTheory_Beal_univBose_q852` of this split import it.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); Lean: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/ProbeCalculus/ReadingLaws.lean (declaration OAI.NumberTheory.Beal.ProbeCalculus.World.sees_finset_sup)

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.WithTop
import Definitions.hex_6f.hex_74.Def_OAIQ852BL005

section

attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
attribute [local instance] Cone.costs

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}

section ReadLogic

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S : Read L A}

namespace World

theorem sees_finset_sup_q852 {κ : Type*} {d : Finset κ} {R : κ → Read L A} :
    W.Sees (d.sup R) x ↔ W.Assigns A x ∧ ∀ j ∈ d, W.Sees (R j) x := by
  sorry

end World
end ReadLogic

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end
