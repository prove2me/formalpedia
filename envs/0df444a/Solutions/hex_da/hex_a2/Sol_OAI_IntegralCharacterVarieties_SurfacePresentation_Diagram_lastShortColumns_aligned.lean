-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortColumns_aligned
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:33:45.51152+00:00
-- url     : https://prove2.me/submissions/13a98db7-3f5b-4123-9ebd-c5888095d1e9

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
import Theorems.hex_6e.hex_d3.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_cutLastColumn_match

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_FramedFlags
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression
variable {F S V : Type} {arity : S → ℕ} (D : Diagram F S V arity)
lemma namedColumnsMatch_refl (s : S) : D.namedColumnsMatch (s:=s) rfl=Equiv.refl _ := by
  apply Equiv.ext
  intro i
  apply Sigma.ext (by rfl)
  apply (Fin.heq_ext_iff rfl).mpr
  rfl
lemma portColumnMatch_named_forward (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) :
    (D.portColumnMatch p u h).trans (D.portNamedColumns u).symm=
      (D.portNamedColumns p).symm.trans (D.namedColumnsMatch h) := by
  apply Equiv.ext
  intro i
  have hh : (((D.portColumnMatch p u h).trans (D.portNamedColumns u).symm) i).1=
      (((D.portNamedColumns p).symm.trans (D.namedColumnsMatch h)) i).1 := by
    change (D.ports.childEquiv u) ((D.ports.childEquiv u).symm
      (finCongr (congrArg arity h) ((D.ports.childEquiv p) i.1)))=_
    exact Equiv.apply_symm_apply _ _
  apply Sigma.ext hh
  apply (Fin.heq_ext_iff (congrArg (D.childDim (D.ports.attach u).1) hh)).mpr
  rfl
lemma portColumnMatch_named (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) :
    ((D.portNamedColumns p).symm.trans (D.namedColumnsMatch h)).trans (D.portNamedColumns u)=
      D.portColumnMatch p u h := by
  rw [←D.portColumnMatch_named_forward p u h, Equiv.trans_assoc,
    Equiv.symm_trans_self,Equiv.trans_refl]
lemma namedColumnsMatch_index {s t : S} (h : s=t) :
    (D.namedColumnsMatch h).trans (blockIndex (D.childDim t)).symm=
      ((blockIndex (D.childDim s)).symm).trans (finCongr (congrArg D.seamDim h)) := by
  subst t
  erw [D.namedColumnsMatch_refl]
  have he : finCongr (congrArg D.seamDim (rfl : s=s))=Equiv.refl _ := by ext i; rfl
  erw [he]
  rfl
lemma portColumnMatch_index (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) :
    (D.portColumnMatch p u h).trans (D.portColumnIndex u)=
      (D.portColumnIndex p).trans (finCongr (congrArg D.seamDim h)) := by
  rw [←D.portColumnMatch_named p u h]
  change ((((D.portNamedColumns p).symm.trans (D.namedColumnsMatch h)).trans
    (D.portNamedColumns u)).trans ((D.portNamedColumns u).symm.trans (blockIndex (D.childDim _)).symm))=
    (((D.portNamedColumns p).symm.trans (blockIndex (D.childDim _)).symm).trans _)
  erw [Equiv.trans_assoc,Equiv.trans_assoc,←Equiv.trans_assoc (D.portNamedColumns u),
    Equiv.self_trans_symm,Equiv.refl_trans, D.namedColumnsMatch_index h]
  exact (Equiv.trans_assoc _ _ _).symm
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_SeamCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI



noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity)
    {α β : Type*} [Fintype α] [Fintype β]

omit [Fintype α] in
/-- Matching local coordinates agree as seam matrix coordinates. -/
lemma common_portColumnIndex
    (p u : LocalPort V D.ports.kind) (s : S) (b c : Bool)
    (hp : D.ports.attach p=(s,b)) (hu : D.ports.attach u=(s,c))
    (h : (D.ports.attach p).1=(D.ports.attach u).1)
    (e : α ≃ (D.vertexRanks p.1).Columns p.2)
    (eu : α ≃ (D.vertexRanks u.1).Columns u.2)
    (hm : e.trans (D.portColumnMatch p u h)=eu) :
    (eu.trans (D.portColumnIndex u)).trans
      (finCongr (congrArg D.seamDim (congrArg Prod.fst hu)))=
    (e.trans (D.portColumnIndex p)).trans
      (finCongr (congrArg D.seamDim (congrArg Prod.fst hp))) := by
  rw [←hm, Equiv.trans_assoc e, D.portColumnMatch_index]
  apply Equiv.ext
  intro i
  apply Fin.ext
  rfl

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_PositiveCoordinates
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
local notation "s" => D.cutOldSeam q w.shape q
local notation "po" => lastShortOldPort (D := D) (q := q) (g := g) (J := J)
  (w := w) (hproper := hproper) (hmax := hmax)
local notation "pn" => lastShortBandPort (D := D) (q := q) (g := g) (J := J)
  (w := w) (hproper := hproper) (hmax := hmax)

lemma lastShortColumns_aligned_oai : D.LastShortColumnsAligned q g J w hproper hmax := by
  change ((D.cutLastNewActualColumns q w).trans ((C0).portColumnIndex (pn))).trans
      (finCongr (congrArg (C0).seamDim (congrArg Prod.fst (D.lastOriginalOutput_attach q w))))=
    ((D.cutLastOldActualColumns q w).trans ((C0).portColumnIndex (po))).trans
      (finCongr (congrArg (C0).seamDim (congrArg Prod.fst (D.lastOldPositive_attach q w))))
  have h := (C0).common_portColumnIndex (po) (pn) (s) true false
    (D.lastOldPositive_attach q w) (D.lastOriginalOutput_attach q w)
    (D.lastAdjacentSame q w) (D.cutLastOldActualColumns q w) (D.cutLastNewActualColumns q w)
    (D.cutLastColumn_match q w)
  exact h

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortColumns_aligned_oai := @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortColumns_aligned_oai
