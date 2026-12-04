-- Prove2me | Theorems.hex_13.hex_96.Thm_OAI_Computability_VPVNP_CompressorRecords_SliceRAM_IndexedPair_visit_native
-- name    : OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair.visit_native
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T19:19:28.724713+00:00
-- url     : https://prove2.me/theorems/13966a5c-adf6-5f7d-8b7b-db3ea1aae456
-- title:
--   OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair.visit_native: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair.visit_native` of [lean/OAI/Computability/VPVNP/CompressorSlicePairVisit.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorSlicePairVisit.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair`, with `open BurstRAM BurstRAM.PrivateRAM Compression.PackingData`):
--
--   ```lean
--   theorem visit_native (p : Fin 6 → Word w) (k : Word w) (m : Memory w)
--       (hs : (m (p 1 + oldIndex p k).val).val + (m (p 2 + oldIndex p k).val).val < 2^w)
--       (ht : (m (p 3 + newIndex p k).val).val + (m (p 4 + newIndex p k).val).val < 2^w) :
--       let M := table.instantiate w p
--       execute M.program 38 (M.program.start k) m [] = some (report p k m (slice p k m))
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.VPVNP.BurstRAM.Memory`, `OAI.Computability.VPVNP.BurstRAM.Word`, `OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config`, `OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Machine` and `OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Template.instantiate` (definitions bundle `OAIQ684E001` of this split); `OAI.Computability.VPVNP.BurstRAM.Report`, `OAI.Computability.VPVNP.BurstRAM.execute`, `OAI.Computability.VPVNP.BurstRAM.Program` and `OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Machine.program` (definitions bundle `OAIQ684E003` of this split); `OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair.newIndex`, `OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair.oldIndex`, `OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair.slice` and `OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair.table` (definitions bundle `OAIQ684E004` of this split); `OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair.report` (definitions bundle `OAIQ684E008` of this split).
--
--   **Used by.** The proofs of `OAI.Computability.VPVNP.CompressorRecords.BlockSlices.ab_run` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe.guarded_walk` of this split import it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorSlicePairVisit.lean (declaration OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair.visit_native)

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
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
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic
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
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.WithBot
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Definitions.hex_78.hex_47.Def_OAIQ684E008

section

attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceRAM.IndexedPair

open BurstRAM BurstRAM.PrivateRAM Compression.PackingData

variable {w : ℕ}

theorem visit_native (p : Fin 6 → Word w) (k : Word w) (m : Memory w)
    (hs : (m (p 1 + oldIndex p k).val).val + (m (p 2 + oldIndex p k).val).val < 2^w)
    (ht : (m (p 3 + newIndex p k).val).val + (m (p 4 + newIndex p k).val).val < 2^w) :
    let M := table.instantiate w p
    execute M.program 38 (M.program.start k) m [] = some (report p k m (slice p k m)) := by
  sorry

end CompressorRecords.SliceRAM.IndexedPair

end VPVNP
end Computability
end OAI
end
