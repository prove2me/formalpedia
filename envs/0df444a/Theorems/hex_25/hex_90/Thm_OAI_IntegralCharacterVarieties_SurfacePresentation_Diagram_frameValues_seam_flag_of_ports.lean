-- Prove2me | Theorems.hex_25.hex_90.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_frameValues_seam_flag_of_ports
-- name    : OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.frameValues_seam_flag_of_ports
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T18:52:41.897073+00:00
-- url     : https://prove2.me/theorems/25902106-06eb-5a55-94f8-1c7e0955fe8e
-- title:
--   OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.frameValues_seam_flag_of_ports: intermediate lemma from OpenAI, Integral points on character varieties of curves
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.frameValues_seam_flag_of_ports` of [lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/FramedFlags.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/FramedFlags.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram`, with `open scoped Classical Matrix`, `open OccurrenceIncidence VertexTable MatrixExpression HomTransport`):
--
--   ```lean
--   lemma frameValues_seam_flag_of_ports (f : D.PortFrames (R:=R))
--       (p u : LocalPort V D.ports.kind) (s : S)
--       (hp : D.ports.attach p=(s,false)) (hu : D.ports.attach u=(s,true))
--       (h : (D.ports.attach p).1=(D.ports.attach u).1)
--       (hs : SameFramedFlag (fun i => D.seamGrade (D.ports.attach p).1 (D.portColumnIndex p i))
--         (f p).linearEquiv
--         ((f u).reindex (D.portColumnMatch p u h) (D.portParentMatch p u h)).linearEquiv) :
--       SameFramedFlag (D.seamGrade s)
--         (matrixUnitEquiv (D.frameValues f s false))
--         (matrixUnitEquiv (D.frameValues f s true))
--   ```
--
--   **Definitions.** The statement is written with `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.portColumnMatch` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.portParentMatch` (definitions bundle `OAIQ529CVS000` of this split); `OAI.IntegralCharacterVarieties.SameFramedFlag`, `OAI.IntegralCharacterVarieties.HomTransport.matrixUnitEquiv`, `OAI.IntegralCharacterVarieties.MatrixIso.linearEquiv`, `OAI.IntegralCharacterVarieties.MatrixIso.reindex`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.LocalPort`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.PortFrames`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.frameValues`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.portColumnIndex`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.seamDim`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.seamGrade`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.vertexRanks`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.table`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.Columns`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.Parent`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.fintypeColumns` and `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks` (the published bundle `Def_OAICharVarSeams000`).
--
--   **Used by.** The proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedFirstShort_seamHolds` of this split imports it.
-- source:
--   OpenAI, Integral points on character varieties of curves, OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 27; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/FramedFlags.lean (declaration OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.frameValues_seam_flag_of_ports)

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
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.List
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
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
import Mathlib.Order.ModularLattice
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_09.hex_a4.Def_OAICharVarSeams000
import Definitions.hex_c1.hex_28.Def_OAIQ529CVS000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression HomTransport
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity)
lemma frameValues_seam_flag_of_ports (f : D.PortFrames (R:=R))
    (p u : LocalPort V D.ports.kind) (s : S)
    (hp : D.ports.attach p=(s,false)) (hu : D.ports.attach u=(s,true))
    (h : (D.ports.attach p).1=(D.ports.attach u).1)
    (hs : SameFramedFlag (fun i => D.seamGrade (D.ports.attach p).1 (D.portColumnIndex p i))
      (f p).linearEquiv
      ((f u).reindex (D.portColumnMatch p u h) (D.portParentMatch p u h)).linearEquiv) :
    SameFramedFlag (D.seamGrade s)
      (matrixUnitEquiv (D.frameValues f s false))
      (matrixUnitEquiv (D.frameValues f s true)) := by
  sorry
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end
