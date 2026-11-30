-- Prove2me | Theorems.hex_12.hex_04.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_cutMirror_frameCoordinates
-- name    : OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutMirror_frameCoordinates
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T18:23:53.254935+00:00
-- url     : https://prove2.me/theorems/1204ef7c-fb56-5645-b534-b49d7794b0b8
-- title:
--   OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutMirror_frameCoordinates: intermediate lemma from OpenAI, Integral points on character varieties of curves
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutMirror_frameCoordinates` of [lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/MirrorCoordinates.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/MirrorCoordinates.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram`, with `open scoped Classical Matrix`, `open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades`):
--
--   ```lean
--   lemma cutMirror_frameCoordinates [Fintype I] (old : D.PortFrames (R:=K))
--       (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
--         (Fin (D.rank (D.ports.facet ⟨q,none⟩)))) :
--       D.CutMirrorFrameCoordinates q w v p e hr old T
--   ```
--
--   **Definitions.** The statement is written with `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.CutMirrorFrameCoordinates` (definitions bundle `OAIQ529CVS003` of this split); `OAI.IntegralCharacterVarieties.MatrixIso`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram`, `OAI.IntegralCharacterVarieties.TwoFlagBand.Secondary`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.PortFrames`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.childDim`, `OAI.IntegralCharacterVarieties.TwoFlagBand.RankShape.Atom`, `OAI.IntegralCharacterVarieties.TwoFlagBand.RankShape.atomicBand`, `OAI.IntegralCharacterVarieties.TwoFlagBand.RankShape.vertexAtoms`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData.localRanks`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData.rank`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.table`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.Columns` and `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand` (the published bundle `Def_OAICharVarSeams000`).
--
--   **Used by.** The proofs of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.mirrorFirst_frameCoordinates` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.mirrorLast_frameCoordinates` of this split import it.
-- source:
--   OpenAI, Integral points on character varieties of curves, OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 27; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/MirrorCoordinates.lean (declaration OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutMirror_frameCoordinates)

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
import Definitions.hex_10.hex_5d.Def_OAIQ529CVS003

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades

variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
variable (v : Fin (w.shape.atomicBand.length+1)) (p : (w.shape.atomicBand.kind v).table.Port)

variable {I : Type} (e : I ≃ (w.shape.vertexAtoms v).localRanks.Columns p)
    (hr : (w.shape.vertexAtoms v).rank ⟨p,none⟩=D.rank (D.ports.facet ⟨q,none⟩))

lemma cutMirror_frameCoordinates [Fintype I] (old : D.PortFrames (R:=K))
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)))) :
    D.CutMirrorFrameCoordinates q w v p e hr old T := by
  sorry

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end
