-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.mirrorLast_frameCoordinates
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:32:59.965304+00:00
-- url     : https://prove2.me/submissions/5340ed82-1042-4a8c-976d-b2b88e858262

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
import Definitions.hex_73.hex_b1.Def_OAICharVarSeams002
import Definitions.hex_b5.hex_e7.Def_OAICharVarSeams007
import Definitions.hex_6e.hex_05.Def_OAICharVarSeams008
import Definitions.hex_28.hex_e9.Def_OAICharVarSeams009
import Definitions.hex_ca.hex_8b.Def_OAIQ529CVS015
import Theorems.hex_bd.hex_8d.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_cutMirrorLastOutput_attach
import Theorems.hex_f3.hex_39.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_cutMirrorSeamColumns_coordinates
import Theorems.hex_87.hex_33.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_cutMirrorSeamRows_coordinates
import Theorems.hex_12.hex_04.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_cutMirror_frameCoordinates
import Theorems.hex_8c.hex_60.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_frameValues_coordinates
import Theorems.hex_78.hex_30.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_sigmaFinCongr_symm_val
import Theorems.hex_9f.hex_2f.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_valuesFromPorts_frameCoordinates_canonical

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_MirrorSeamCoordinates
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
    (handle : (D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax).HandleValues (R:=K))
local notation "C" => D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax
local notation "FF" => D.markedCutFrames q w hproper hmax (D.portFrame g) T
local notation "C0" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
local notation "FF0" => D.namedCutPortFrames q w (D.portFrame g) T
local notation "Y" => mirrorInnerTransport (D := D) (q := q) (g := g) (J := J) (T := T)

lemma mirrorLast_frameCoordinates_oai :
    D.MirrorLastFrameCoordinates q g J w T hproper hmax := by
  intro hh
  have hcanonical := valuesFromPorts_frameCoordinates_canonical (C) (FF)
    (D.refinedCutSideValues q w.shape rfl w.rowRanks w.colRanks (fun a => g (.side a)) J (Y))
    hh (D.cutShortSeam q w.shape true) true
    (D.cutMirrorSeamColumns q w) (D.cutMirrorSeamRows q w)
  have hcoordinates := (C0).frameValues_coordinates (FF0)
    ⟨.inr (.inr (Fin.last w.shape.atomicBand.length)),(w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).mirrorPort (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output⟩
    (D.cutShortSeam q w.shape true) true (D.cutMirrorLastOutput_attach q w)
    (D.cutMirrorActualColumns q w (Fin.last w.shape.atomicBand.length) (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output w.lastColumns.symm)
    (D.cutMirrorActualRows q w (Fin.last w.shape.atomicBand.length) (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output w.lastParent_rank)
    (D.cutMirrorSeamColumns q w) (D.cutMirrorSeamRows q w)
    (D.cutMirrorSeamColumns_coordinates q w (Fin.last w.shape.atomicBand.length) (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output w.lastColumns.symm true
      (D.cutMirrorLastOutput_attach q w)
      (by
        intro i
        change ((w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).childEnumeration (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output (w.lastChild.symm i.1)).val=i.1.val
        simp only [IdentifiedBand.lastChild,Equiv.symm_trans_apply,Equiv.apply_symm_apply]
        rfl)
      (sigmaFinCongr_symm_val (m := D.childDim q) w.lastChild w.lastChild_rank))
    (D.cutMirrorSeamRows_coordinates q w (Fin.last w.shape.atomicBand.length) (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output w.lastParent_rank true
      (D.cutMirrorLastOutput_attach q w))
  have hframe := D.cutMirror_frameCoordinates q w (Fin.last w.shape.atomicBand.length) (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output w.lastColumns.symm w.lastParent_rank
      (D.portFrame g) T
  unfold CutMirrorFrameCoordinates at hframe
  exact hcanonical.trans (hcoordinates.trans hframe)

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.mirrorLast_frameCoordinates_oai := @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.mirrorLast_frameCoordinates_oai
