-- Prove2me | Theorems.hex_42.hex_35.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_lastShortCanonicalNew_frameCoordinates
-- name    : OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortCanonicalNew_frameCoordinates
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T18:33:30.128065+00:00
-- url     : https://prove2.me/theorems/4235f63a-099d-5334-8169-cfe788fff431
-- title:
--   OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortCanonicalNew_frameCoordinates: intermediate lemma from OpenAI, Integral points on character varieties of curves
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortCanonicalNew_frameCoordinates` of [lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/PositiveCoordinates.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/PositiveCoordinates.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram`, with `open scoped Classical Matrix`, `open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades HomTransport`):
--
--   ```lean
--   lemma lastShortCanonicalNew_frameCoordinates
--       (hc : D.LastShortColumnsAligned q g J w hproper hmax)
--       (hr : D.LastShortRowsAligned q g J w hproper hmax) :
--       D.LastShortCanonicalNewFrameCoordinates q g J w T
--   ```
--
--   **Definitions.** The statement is written with `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.LastShortCanonicalNewFrameCoordinates` (definitions bundle `OAIQ529CVS011` of this split); `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.LastShortColumnsAligned` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.LastShortRowsAligned` (definitions bundle `OAIQ529CVS014` of this split); `OAI.IntegralCharacterVarieties.MatrixIso`, `OAI.IntegralCharacterVarieties.MatrixIso.linearEquiv`, `OAI.IntegralCharacterVarieties.MatrixIso.unit`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.Generator`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.Proper`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.childDim`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.generatorRank`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.namedParentLinear` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.namedSeamFrame` (the published bundle `Def_OAICharVarSeams000`).
--
--   **Used by.** The proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortNew_frameCoordinates` of this split imports it.
-- source:
--   OpenAI, Integral points on character varieties of curves, OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 27; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/PositiveCoordinates.lean (declaration OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortCanonicalNew_frameCoordinates)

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
import Definitions.hex_88.hex_a2.Def_OAIQ529CVS014

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades HomTransport

variable {F S V K R : Type} {arity : S → ℕ} [Field K] [CommRing R]
    (D : Diagram F S V arity) (q : S) [Finite V]
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)
    (J : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))) K)ˣ)
    (w : IdentifiedBand (D.childDim q) (D.namedSeamFrame q (g (.frame q false)))
      (((D.namedSeamFrame q (g (.frame q false))).trans (D.namedParentLinear q g)).trans
        (MatrixIso.unit J).linearEquiv.symm))
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
    (hproper : D.Proper) (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))
    (φ : R →+* K)
    (Y : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))) K)ˣ)
    (handle : (D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax).HandleValues (R:=K))
local notation "C0" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
local notation "FF0" => D.namedCutPortFrames q w (D.portFrame g) T
local notation "s" => D.cutOldSeam q w.shape q
local notation "pn" => lastShortBandPort (D := D) (q := q) (g := g) (J := J)
  (w := w) (hproper := hproper) (hmax := hmax)

lemma lastShortCanonicalNew_frameCoordinates
    (hc : D.LastShortColumnsAligned q g J w hproper hmax)
    (hr : D.LastShortRowsAligned q g J w hproper hmax) :
    D.LastShortCanonicalNewFrameCoordinates q g J w T := by
  sorry

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end
