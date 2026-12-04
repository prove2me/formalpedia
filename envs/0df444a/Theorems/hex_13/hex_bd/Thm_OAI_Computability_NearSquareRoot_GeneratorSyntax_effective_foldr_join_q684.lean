-- Prove2me | Theorems.hex_13.hex_bd.Thm_OAI_Computability_NearSquareRoot_GeneratorSyntax_effective_foldr_join_q684
-- name    : OAI.Computability.NearSquareRoot.GeneratorSyntax.effective_foldr_join_q684
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T05:01:53.115372+00:00
-- url     : https://prove2.me/theorems/13bd130f-3c40-5d00-a5d4-1f110ea9e3a8
-- title:
--   OAI.Computability.NearSquareRoot.GeneratorSyntax.effective_foldr_join_q684: intermediate lemma from OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.NearSquareRoot.GeneratorSyntax.effective_foldr_join` of [lean/OAI/Computability/NearSquareRoot/ScheduleGeneratorSyntaxFoldJoin.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/ScheduleGeneratorSyntaxFoldJoin.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.NearSquareRoot.GeneratorSyntax`, with `open IntegerMultiplication`):
--
--   ```lean
--   theorem effective_foldr_join_q684 {l : X → List B} {p : X → B → Prog A} {z : X → Prog A}
--       (hl : Computable l) (hp : Effective letter (fun v : X × B => p v.1 v.2))
--       (hz : Effective letter z) :
--       Effective letter (fun x => (l x).foldr (fun b s => (p x b).join s) (z x))
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.NearSquareRoot.GeneratorSyntax.Effective` (definitions bundle `OAIQ684N002` of this split); `OAI.Computability.IntegerMultiplication.Prog` (the published bundle `Def_OAIQ684E000`).
--
--   **Used by.** The proof of `OAI.Computability.NearSquareRoot.InterchangeROMFamily.exists_native_family_q684` of this split imports it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/ScheduleGeneratorSyntaxFoldJoin.lean (declaration OAI.Computability.NearSquareRoot.GeneratorSyntax.effective_foldr_join)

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
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_de.hex_6f.Def_OAIQ684N002

section

attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorSyntax
open IntegerMultiplication
variable {X B : Type} [Primcodable X] [Primcodable B]

variable {A : Type} [Fintype A] (letter : A ↪ ℕ)

set_option maxHeartbeats 800000 in
theorem effective_foldr_join_q684 {l : X → List B} {p : X → B → Prog A} {z : X → Prog A}
    (hl : Computable l) (hp : Effective letter (fun v : X × B => p v.1 v.2))
    (hz : Effective letter z) :
    Effective letter (fun x => (l x).foldr (fun b s => (p x b).join s) (z x)) := by
  sorry

end GeneratorSyntax

end NearSquareRoot
end Computability
end OAI
end
