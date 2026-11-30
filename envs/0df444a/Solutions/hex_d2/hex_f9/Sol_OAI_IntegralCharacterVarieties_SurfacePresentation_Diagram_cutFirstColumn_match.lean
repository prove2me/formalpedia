-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirstColumn_match
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:28:57.842316+00:00
-- url     : https://prove2.me/submissions/f904736b-d0ac-4b0d-8f5a-104e0b3322a1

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
import Definitions.hex_a6.hex_94.Def_OAIQ529CVS016
import Theorems.hex_78.hex_30.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_sigmaFinCongr_symm_val
import Theorems.hex_e3.hex_93.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_sigmaFinRefl_symm_val

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_PortCoordinates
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
omit [Finite V] in
lemma portChildMatch_enumeration (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) (c) :
    (((D.ports.kind u.1).childEnumeration u.2) (D.portChildMatch p u h c)).val=
      (((D.ports.kind p.1).childEnumeration p.2) c).val := by
  unfold portChildMatch PortAssembly.childEquiv
  simp only [Equiv.trans_apply,Equiv.symm_trans_apply,Equiv.apply_symm_apply]
  rfl
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades
variable {F S V : Type} {arity : S → ℕ}
    (D : Diagram F S V arity)
lemma portChildMatch_eq_of_enumeration (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1)
    (e : (D.ports.kind p.1).table.Child p.2 ≃ (D.ports.kind u.1).table.Child u.2)
    (he : ∀ c, (((D.ports.kind u.1).childEnumeration u.2) (e c)).val=
      (((D.ports.kind p.1).childEnumeration p.2) c).val) :
    D.portChildMatch p u h=e := by
  apply Equiv.ext
  intro c
  apply ((D.ports.kind u.1).childEnumeration u.2).injective
  apply Fin.ext
  exact (D.portChildMatch_enumeration p u h c).trans (he c).symm
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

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
local notation "oo" => D.ports.attach.symm (q,false)

omit [Finite V] in
lemma cutFirstChild_enumeration (c : (D.ports.kind (oo).1).table.Child (oo).2) :
    (((w.shape.atomicBand.kind 0).childEnumeration (w.shape.atomicBand.kind 0).input)
      (D.cutFirstChild q w c)).val=
      (((D.ports.kind (oo).1).childEnumeration (oo).2) c).val := by
  unfold cutFirstChild IdentifiedBand.firstChild PortAssembly.childEquiv
  simp only [Equiv.trans_apply,Equiv.symm_trans_apply,Equiv.apply_symm_apply]
  rfl

lemma firstChildMatch :
    D.firstCutChildTransport q w=D.cutFirstChild q w := by
  change (C).portChildMatch ⟨.inl (oo).1,(oo).2⟩
    ⟨.inr (.inl 0),(w.shape.atomicBand.kind 0).input⟩
    (D.firstAdjacentSame q w)=D.cutFirstChild q w
  apply (C).portChildMatch_eq_of_enumeration
  exact D.cutFirstChild_enumeration q w
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_ShortCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades
lemma sigmaFin_ext_val {I : Type} {n : I → ℕ}
    (a b : (i : I) × Fin (n i)) (h : a.1=b.1) (hv : a.2.val=b.2.val) : a=b := by
  apply Sigma.ext h
  exact (Fin.heq_ext_iff (congrArg n h)).mpr hv

variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
local notation "oo" => D.ports.attach.symm (q,false)
local notation "h0" => congrArg Prod.fst (D.ports.attach.apply_symm_apply (q,false))
local notation "pp" => Kind.input (w.shape.atomicBand.kind 0)

lemma cutFirstColumn_match_oai : D.FirstCutColumnsCompatible q w := by
  change (D.cutFirstOldActualColumns q w).trans
    ((C).portColumnMatch ⟨.inl (oo).1,(oo).2⟩ ⟨.inr (.inl 0),(pp)⟩
      (D.firstAdjacentSame q w))=D.cutFirstNewActualColumns q w
  apply Equiv.ext
  intro i
  have hc : (((D.cutFirstOldActualColumns q w).trans
      ((C).portColumnMatch ⟨.inl (oo).1,(oo).2⟩ ⟨.inr (.inl 0),(pp)⟩
        (D.firstAdjacentSame q w))) i).1=(D.cutFirstNewActualColumns q w i).1 := by
    change (C).portChildMatch _ _ (D.firstAdjacentSame q w) _=_
    have hm := Equiv.congr_fun (D.firstChildMatch q w)
      ((D.cutFirstOldActualColumns q w i).1)
    apply hm.trans
    change w.firstChild.symm ((finCongr (congrArg arity (h0)))
      ((D.ports.childEquiv (oo)) ((D.ports.childEquiv (oo)).symm
        ((finCongr (congrArg arity (h0))).symm i.1))))=w.firstChild.symm i.1
    exact congrArg w.firstChild.symm
      ((congrArg (finCongr (congrArg arity (h0)))
        ((D.ports.childEquiv (oo)).apply_symm_apply
          ((finCongr (congrArg arity (h0))).symm i.1))).trans
        ((finCongr (congrArg arity (h0))).apply_symm_apply i.1))
  apply sigmaFin_ext_val _ _ hc
  change ((D.cutFirstOldColumns q) i).2.val=(w.firstColumns.symm i).2.val
  have h1 : ((D.namedColumnsMatch (h0)).symm i).2.val=i.2.val := by
    exact sigmaFinCongr_symm_val (m := D.childDim q)
      (finCongr (congrArg arity (h0)))
      (fun j=>congrArg (fun a=>D.rank (D.ports.facet a)) (side_child_congr (h0) j)) i
  have h2 : (D.portNamedColumns (oo) ((D.namedColumnsMatch (h0)).symm i)).2.val=
      ((D.namedColumnsMatch (h0)).symm i).2.val := by
    exact sigmaFinRefl_symm_val (m := D.childDim (D.ports.attach (oo)).1)
      (D.ports.childEquiv (oo)) _
  have h3 : (w.firstColumns.symm i).2.val=i.2.val := by
    exact sigmaFinCongr_symm_val (m := D.childDim q) w.firstChild w.firstChild_rank i
  exact h2.trans (h1.trans h3.symm)
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirstColumn_match_oai := @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirstColumn_match_oai
