-- Prove2me | Theorems.hex_43.hex_60.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_marked_frameValues
-- name    : OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.marked_frameValues
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T18:21:16.565746+00:00
-- url     : https://prove2.me/theorems/4360c52c-0903-5a62-8e4c-fb07a54345b8
-- title:
--   OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.marked_frameValues: intermediate lemma from OpenAI, Integral points on character varieties of curves
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.marked_frameValues` of [lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/BoundaryMarking.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/BoundaryMarking.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram`, with `open scoped Classical`, `open OccurrenceIncidence`):
--
--   ```lean
--   lemma marked_frameValues (f : (D.refinedCutDiagram q d hp hc hc').PortFrames (R:=R))
--       (s : _) (b : Bool) :
--       (D.refinedMarkedDiagram q d hp hc hc' hproper hmax).frameValues f s b=
--       (D.refinedCutDiagram q d hp hc hc').frameValues f s b
--   ```
--
--   **Definitions.** The statement is written with `OAI.IntegralCharacterVarieties.OccurrenceIncidence.LocalPort`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAt`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.doubleDecoration`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.graftWiring`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.mirrorKind`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.portSignature`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.sumKind`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram`, `OAI.IntegralCharacterVarieties.TwoFlagBand.RankShape`, `OAI.IntegralCharacterVarieties.TwoFlagBand.Secondary`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.RefinedBandFacet`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.mapFacet`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.refinedBandForSeam`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.seamChildren`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.seamSignature`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.DoubleInternal`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_signatureMatch`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortWiring.Seam`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortWiring.seamArity`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VariableGallery.internalMinus`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VariableGallery.internalPlus`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.PortFrames`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.Proper`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.frameValues`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.refinedCutDiagram`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.seamDim`, `OAI.IntegralCharacterVarieties.TwoFlagBand.RankShape.atomicBand`, `OAI.IntegralCharacterVarieties.TwoFlagBand.RankShape.secondaryRank`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.table`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.FreshStrip`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.doublePatch`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.double_signature_minus`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.double_signature_plus`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.patch`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.patch_signatureMatch`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.shortFirst` and `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.shortLast` (the published bundle `Def_OAICharVarSeams000`); `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.refinedMarkedDiagram` (the published bundle `Def_OAICharVarSeams008`).
--
--   **Used by.** The proofs of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_mirrorInternalSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_negativeSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_originalInternalSeams` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_positiveSeams` of this split import it.
-- source:
--   OpenAI, Integral points on character varieties of curves, OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 27; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/BoundaryMarking.lean (declaration OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.marked_frameValues)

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
import Definitions.hex_6e.hex_05.Def_OAICharVarSeams008

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical
open OccurrenceIncidence
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]

variable (D : Diagram F S V arity) (q : S) [Finite V]
    {r : ℕ} (d : TwoFlagBand.RankShape (arity q) (arity q) r)
    (hp : D.rank (D.ports.facet ⟨q,none⟩)=r)
    (hc : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.row i))
    (hc' : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.col i))
    (hproper : D.Proper) (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))

lemma marked_frameValues (f : (D.refinedCutDiagram q d hp hc hc').PortFrames (R:=R))
    (s : _) (b : Bool) :
    (D.refinedMarkedDiagram q d hp hc hc' hproper hmax).frameValues f s b=
    (D.refinedCutDiagram q d hp hc hc').frameValues f s b := by
  sorry
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end
