-- Prove2me | Theorems.hex_30.hex_d1.Thm_OAI_NumberTheory_ABC_Effective_Fold_Plan_ec41470_3400_1g1_4081_q842
-- name    : OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4081_q842
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T01:33:57.794364+00:00
-- url     : https://prove2.me/theorems/30d12fb4-a7fc-592a-8e46-9581baebc7ef
-- title:
--   OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4081_q842: intermediate lemma from OpenAI, The abc conjecture
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4081` of [lean/OAI/NumberTheory/ABC/Effective/Fold/NetworkConstruction.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/NetworkConstruction.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.ABC.Effective.Fold.Plan`, with `open ABC Decoder Transport Real`):
--
--   ```lean
--   theorem ec41470_3400_1g1_4081_q842 :
--       ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (ec41470_3400_1g1_22 (ec41470_3400_1g1_486 p r) (ec41470_3400_1g1_1168 p)) (ec41470_3400_1g1_22 (ec41470_3400_1g1_541 p) (ec41470_3400_1g1_1168 p)) → And (ec41470_3400_1g1_22 (ec41470_3400_1g1_542 p) (ec41470_3400_1g1_1168 p)) (And (ec41470_3400_1g1_22 (ec41470_3400_1g1_486 p r) (ec41470_3400_1g1_1168 p)) (ec41470_3400_1g1_22 (ec41470_3400_1g1_541 p) (ec41470_3400_1g1_1168 p)))
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.ABC.Effective.Params` and `OAI.NumberTheory.ABC.Effective.Fold.Plan` (definitions bundle `OAIQ842AE000` of this split); `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_22` (definitions bundle `OAIQ842AE002` of this split); `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_1168`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_486`, `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_541` and `OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_542` (definitions bundle `OAIQ842AE009` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.ABC.Effective.Fold.Plan.leg_q842` of this split imports it.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/NetworkConstruction.lean (declaration OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4081)

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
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
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_19.hex_d4.Def_OAIQ842AE009

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

namespace Plan

noncomputable section

variable {p : Params} (r : Plan p) {P : PacketSys (G p.s ℤ)} (b : Pad p P r.pad)

theorem ec41470_3400_1g1_4081_q842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (ec41470_3400_1g1_22 (ec41470_3400_1g1_486 p r) (ec41470_3400_1g1_1168 p)) (ec41470_3400_1g1_22 (ec41470_3400_1g1_541 p) (ec41470_3400_1g1_1168 p)) → And (ec41470_3400_1g1_22 (ec41470_3400_1g1_542 p) (ec41470_3400_1g1_1168 p)) (And (ec41470_3400_1g1_22 (ec41470_3400_1g1_486 p r) (ec41470_3400_1g1_1168 p)) (ec41470_3400_1g1_22 (ec41470_3400_1g1_541 p) (ec41470_3400_1g1_1168 p))) := by
  sorry

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end
