-- Prove2me | Theorems.hex_0f.hex_92.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_cutLastRows_finCongr
-- name    : OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastRows_finCongr
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T18:52:42.388585+00:00
-- url     : https://prove2.me/theorems/0f922629-a1f2-5a5c-8dfb-ea49a8a63e6e
-- title:
--   OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastRows_finCongr: intermediate lemma from OpenAI, Integral points on character varieties of curves
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastRows_finCongr` of [lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/SeamCoordinates.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/SeamCoordinates.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram`, with `open scoped Classical Matrix`, `open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades`):
--
--   ```lean
--   lemma cutLastRows_finCongr : D.cutLastRows q w=
--       finCongr ((D.cutOldSideRank q w.shape rfl w.rowRanks w.colRanks q none).symm.trans
--         ((C).seamRank (s)))
--   ```
--
--   **Definitions.** The statement is written with `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutOldSeam`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutOldSeam_arity` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutOldSideRank` (definitions bundle `OAIQ529CVS000` of this split); `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastRows` (definitions bundle `OAIQ529CVS011` of this split); `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.LocalPort`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAt`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.doubleDecoration`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.graftWiring`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.mirrorKind`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.portSignature`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.sumKind`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram`, `OAI.IntegralCharacterVarieties.TwoFlagBand.Secondary`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.colRanks`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.rowRanks`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.BandGraft.wiring`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.mapFacet`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.refinedBandForSeam`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.seamChildren`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.seamSignature`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.DoubleInternal`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_signatureMatch`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortWiring.Seam`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortWiring.seamArity`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VariableGallery.internalMinus`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VariableGallery.internalPlus`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.childDim`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.refinedCutDiagram`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.seamDim`, `OAI.IntegralCharacterVarieties.TwoFlagBand.RankShape.atomicBand`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.table`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.FreshStrip`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.doublePatch`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.double_signature_minus`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.double_signature_plus`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.patch`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.patch_signatureMatch`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.shortFirst` and `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.shortLast` (the published bundle `Def_OAICharVarSeams000`).
--
--   **Used by.** The proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortParent_coordinates` of this split imports it.
-- source:
--   OpenAI, Integral points on character varieties of curves, OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 27; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/SeamCoordinates.lean (declaration OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastRows_finCongr)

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
import Definitions.hex_71.hex_b4.Def_OAIQ529CVS011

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
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
local notation "s" => D.cutOldSeam q w.shape q

lemma cutLastRows_finCongr : D.cutLastRows q w=
    finCongr ((D.cutOldSideRank q w.shape rfl w.rowRanks w.colRanks q none).symm.trans
      ((C).seamRank (s))) := by
  sorry

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end
