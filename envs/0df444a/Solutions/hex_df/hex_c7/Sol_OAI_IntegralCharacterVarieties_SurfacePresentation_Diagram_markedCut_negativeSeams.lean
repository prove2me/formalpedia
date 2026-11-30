-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_negativeSeams
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:27:49.478443+00:00
-- url     : https://prove2.me/submissions/05e0a854-3074-4ad2-a2cf-fb179db14f3b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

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
import Definitions.hex_0a.hex_32.Def_OAICharVarSeams005
import Definitions.hex_b5.hex_e7.Def_OAICharVarSeams007
import Definitions.hex_6e.hex_05.Def_OAICharVarSeams008
import Definitions.hex_28.hex_e9.Def_OAICharVarSeams009
import Definitions.hex_fd.hex_a6.Def_OAIQ529CVS005
import Definitions.hex_1a.hex_23.Def_OAIQ529CVS006
import Definitions.hex_61.hex_20.Def_OAIQ529CVS007
import Theorems.hex_73.hex_82.Thm_OAI_IntegralCharacterVarieties_NamedBandGrades_IdentifiedBand_transverse_frame_seam
import Theorems.hex_43.hex_60.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_marked_frameValues

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Cutting_RefinedDiagram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Boundary orbits of the refined inverse-band diagram.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity)

lemma frameValues_attach (f : D.PortFrames (R:=R)) (p : LocalPort V D.ports.kind) :
    D.frameValues f (D.ports.attach p).1 (D.ports.attach p).2=D.localFrameUnit f p := by
  unfold frameValues
  generalize_proofs h
  have aux {I : Type} (T : I → Type) (w : (i : I) → T i)
      {i j : I} (he : i=j) (ht : T i=T j) : cast ht (w i)=w j := by
    subst j
    rfl
  exact aux _ (D.localFrameUnit f) (D.ports.attach.symm_apply_apply p) h

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Cutting_GraftValues
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Transport values on the old and inserted sides of an inverse-band graft.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical Matrix
open VertexTable
variable {F S V W I R : Type} {arity : S → ℕ} [CommRing R]
    (A : PortAssembly F S V arity) {kind : W → Kind}
    (P : PortPatch kind I Bool Bool) (d : (w : W) → Decoration (kind w) F)
    (q : S) (hi : P.SignatureMatch d)
    (hp : ∀ b,portSignature d (P.plus (.inr b)).val=A.seamSignature q)
    (hm : ∀ b,portSignature d (P.minus (.inr b)).val=A.seamSignature q)
local notation "C" => graftAssembly A P d q hi hp hm
local notation "E" => graftSideEquiv A P d q hi hp hm
local notation "a" => graftLabelArity A P d q hi hp hm
variable (rank : F → ℕ)

lemma graftSideValues_coord (old : (s : Side S arity) → FacetUnit (R:=R) rank (A.facet s))
    (short : Bool → (i : Option (Fin (arity q))) → FacetUnit (R:=R) rank (A.facet ⟨q,i⟩))
    (z : S ⊕ (I ⊕ Bool)) (i : Option (Fin (a z))) :
    graftSideValues A P d q hi hp hm rank old short (E ⟨z,i⟩)=
      graftLabelValues A P d q hi hp hm rank old short z i := by
  exact Equiv.piCongrLeft_apply_apply (fun s => FacetUnit (R:=R) rank ((C).facet s))
    (E) (fun v => graftLabelValues A P d q hi hp hm rank old short v.1 v.2) ⟨z,i⟩

end IntegralCharacterVarieties.OccurrenceIncidence
end

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence
open scoped Classical Matrix
open VertexTable SurfacePresentation.Diagram
variable {F S V W I R : Type} {arity : S → ℕ} [CommRing R]
    (A : PortAssembly F S V arity) {kind : W → Kind}
    (P : PortPatch kind I Bool Bool) (d : (w : W) → Decoration (kind w) F)
    (q : S) (hi : P.SignatureMatch d)
    (hp : ∀ b,portSignature d (P.plus (.inr b)).val=A.seamSignature q)
    (hm : ∀ b,portSignature d (P.minus (.inr b)).val=A.seamSignature q)
local notation "E" => graftSideEquiv A P d q hi hp hm
local notation "a" => graftLabelArity A P d q hi hp hm
variable (rank : F → ℕ)
    (old : (s : Side S arity) → FacetUnit (R:=R) rank (A.facet s))
    (short : Bool → (i : Option (Fin (arity q))) → FacetUnit (R:=R) rank (A.facet ⟨q,i⟩))

lemma graftSideValues_internal (j : I) (i : Option (Fin (a (.inr (.inl j))))) :
    graftSideValues A P d q hi hp hm rank old short (E ⟨.inr (.inl j),i⟩)=1 := by
  rw [graftSideValues_coord]
  rfl

end IntegralCharacterVarieties.OccurrenceIncidence
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_BandCut
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Generator coordinates for a nonseparating cut

The cut sides and endpoint frames determine the new generator coordinates.
Their seam and vertex equations follow from the full-block refinement identities.
-/

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
variable {A : Type} [CommRing A]

lemma rebaseUnit_iso {m n : ℕ} (h : m=n) (x : (Matrix (Fin m) (Fin m) A)ˣ) :
    MatrixIso.unit (rebaseUnit h x)=
      (MatrixIso.unit x).reindex (finCongr h.symm) (finCongr h.symm) := by subst n; rfl

end IntegralCharacterVarieties.SurfacePresentation.Diagram
namespace IntegralCharacterVarieties.MatrixExpression
open scoped Classical Matrix
open SurfacePresentation.Diagram
variable {R A E : Type} [CommRing R] [CommRing A] {rank : E → ℕ}

lemma Term.eval_cast_unit (φ : R →+* A)
    (g : (e : E) → (Matrix (Fin (rank e)) (Fin (rank e)) A)ˣ)
    {n m : ℕ} (h : n=m) (t : Term R E rank n) :
    (cast (congrArg (Term R E rank) h) t).eval φ g = rebaseUnit h (t.eval φ g) := by
  subst m; rfl

lemma blockUnit_one {k : ℕ} (d : Fin k → ℕ) :
    blockUnit (R:=A) d (fun _ => 1)=1 := by
  apply Units.ext
  change (Matrix.blockDiagonal' (1 : (j : Fin k) → Matrix (Fin (d j)) (Fin (d j)) A)).submatrix
    (blockIndex d) (blockIndex d)=1
  rw [Matrix.blockDiagonal'_one]
  exact Matrix.submatrix_one_equiv _

end IntegralCharacterVarieties.MatrixExpression

end

end OAI
end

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

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity)
lemma portColumnMatch_from_index (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) :
    (D.portColumnIndex p).symm.trans (D.portColumnMatch p u h)=
      (finCongr (congrArg D.seamDim h)).trans (D.portColumnIndex u).symm := by
  apply Equiv.ext
  intro i
  apply (D.portColumnIndex u).injective
  have hh := Equiv.congr_fun (D.portColumnMatch_index p u h) ((D.portColumnIndex p).symm i)
  simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using hh
lemma portParentMatch_from_index (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1) :
    (D.portRowIndex p).symm.trans (D.portParentMatch p u h)=
      (finCongr (congrArg D.seamDim h)).trans (D.portRowIndex u).symm := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  rfl
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_FrameTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Transport of local frames along seams

The column and parent coordinate identifications transport local frame matrices
between the two ends of a surface seam.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity)
lemma localFrameUnit_match (f : D.PortFrames (R:=R)) (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1)
    (hs : (f u).reindex (D.portColumnMatch p u h) (D.portParentMatch p u h)=f p) :
    (MatrixIso.unit (D.localFrameUnit f u)).reindex
      (finCongr (congrArg D.seamDim h)) (finCongr (congrArg D.seamDim h))=
      MatrixIso.unit (D.localFrameUnit f p) := by
  have hh := congrArg (fun z => z.reindex (D.portColumnIndex p).symm (D.portRowIndex p).symm) hs
  simp only [MatrixIso.reindex_reindex_eq,D.portColumnMatch_from_index,D.portParentMatch_from_index] at hh
  simpa only [localFrameUnit,MatrixIso.unit_toUnit,MatrixIso.reindex_reindex_eq] using hh
lemma localFrameUnit_rebase_match (f : D.PortFrames (R:=R)) (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1)
    (hs : (f u).reindex (D.portColumnMatch p u h) (D.portParentMatch p u h)=f p) :
    rebaseUnit (congrArg D.seamDim h).symm (D.localFrameUnit f u)=D.localFrameUnit f p := by
  have hh := D.localFrameUnit_match f p u h hs
  have he : finCongr (congrArg D.seamDim h)=finCongr (congrArg D.seamDim h).symm.symm := rfl
  rw [he,←rebaseUnit_iso] at hh
  exact congrArg MatrixIso.toUnit hh
lemma frameValues_match (f : D.PortFrames (R:=R)) (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1)
    (hs : (f u).reindex (D.portColumnMatch p u h) (D.portParentMatch p u h)=f p) :
    rebaseUnit (congrArg D.seamDim h).symm
      (D.frameValues f (D.ports.attach u).1 (D.ports.attach u).2)=
      D.frameValues f (D.ports.attach p).1 (D.ports.attach p).2 := by
  rw [D.frameValues_attach,D.frameValues_attach]
  exact D.localFrameUnit_rebase_match f p u h hs
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_PortCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks
open scoped Classical Matrix
variable {R : Type} [CommRing R] {k l : Kind} {d d' : LocalRanks k} {e e' : LocalRanks l}
lemma transportFrames_seam (hd : d=d') (he : e=e')
    (f : (p : k.table.Port) → MatrixIso R (d.Columns p) (d.Parent p))
    (g : (p : l.table.Port) → MatrixIso R (e.Columns p) (e.Parent p))
    (p : k.table.Port) (q : l.table.Port)
    (c : d.Columns p ≃ e.Columns q) (r : d.Parent p ≃ e.Parent q)
    (hs : (g q).reindex c r=f p) :
    (transportFrames he g q).reindex
      (((columnCongr hd p).symm.trans c).trans (columnCongr he q))
      (((parentCongr hd p).symm.trans r).trans (parentCongr he q))=
      transportFrames hd f p := by
  subst d'
  subst e'
  have hc (a : LocalRanks k) (p : k.table.Port) : columnCongr (d:=a) rfl p=Equiv.refl _ := Equiv.ext (fun _ => rfl)
  have hr (a : LocalRanks k) (p : k.table.Port) : parentCongr (d:=a) rfl p=Equiv.refl _ := by ext i; rfl
  have hc' (a : LocalRanks l) (p : l.table.Port) : columnCongr (d:=a) rfl p=Equiv.refl _ := Equiv.ext (fun _ => rfl)
  have hr' (a : LocalRanks l) (p : l.table.Port) : parentCongr (d:=a) rfl p=Equiv.refl _ := by ext i; rfl
  rw [hc,hr,hc',hr']
  change (g q).reindex (((Equiv.refl _).trans c).trans (Equiv.refl _))
    (((Equiv.refl _).trans r).trans (Equiv.refl _))=f p
  simpa only [Equiv.refl_trans,Equiv.trans_refl] using hs
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks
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
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks
open scoped Classical Matrix
variable {k l : Kind} {d d' : LocalRanks k} {e e' : LocalRanks l}
lemma columnCongr_sandwich (hd : d=d') (he : e=e')
    (p : k.table.Port) (q : l.table.Port)
    (c c' : k.table.Child p ≃ l.table.Child q) (hcc : c=c')
    (hc : ∀ a,d.rank p (some a)=e.rank q (some (c a)))
    (hc' : ∀ a,d'.rank p (some a)=e'.rank q (some (c' a))) :
    (((columnCongr hd p).symm.trans (Equiv.sigmaCongr c (fun a=>finCongr (hc a)))).trans
      (columnCongr he q))=Equiv.sigmaCongr c' (fun a=>finCongr (hc' a)) := by
  subst d'
  subst e'
  subst c'
  apply Equiv.ext
  intro i
  apply Sigma.ext
  · rfl
  · rfl
lemma parentCongr_sandwich (hd : d=d') (he : e=e')
    (p : k.table.Port) (q : l.table.Port)
    (h : d.rank p none=e.rank q none) (h' : d'.rank p none=e'.rank q none) :
    (((parentCongr hd p).symm.trans (finCongr h)).trans
      (parentCongr he q))=finCongr h' := by
  ext i
  rfl
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity)
lemma transported_portFrame_match (p u : LocalPort V D.ports.kind)
    (h : (D.ports.attach p).1=(D.ports.attach u).1)
    {d : LocalRanks (D.ports.kind p.1)} {e : LocalRanks (D.ports.kind u.1)}
    (hd : d=D.vertexRanks p.1) (he : e=D.vertexRanks u.1)
    (f : (v : (D.ports.kind p.1).table.Port) → MatrixIso R (d.Columns v) (d.Parent v))
    (g : (v : (D.ports.kind u.1).table.Port) → MatrixIso R (e.Columns v) (e.Parent v))
    (c : (D.ports.kind p.1).table.Child p.2 ≃ (D.ports.kind u.1).table.Child u.2)
    (hcc : c=D.portChildMatch p u h)
    (hc : ∀ a,d.rank p.2 (some a)=e.rank u.2 (some (c a)))
    (hr : d.rank p.2 none=e.rank u.2 none)
    (hs : (g u.2).reindex (Equiv.sigmaCongr c (fun a=>finCongr (hc a))) (finCongr hr)=f p.2) :
    (LocalRanks.transportFrames he g u.2).reindex
      (D.portColumnMatch p u h) (D.portParentMatch p u h)=
      LocalRanks.transportFrames hd f p.2 := by
  have hh := LocalRanks.transportFrames_seam hd he f g p.2 u.2
    (Equiv.sigmaCongr c (fun a=>finCongr (hc a))) (finCongr hr) hs
  rw [LocalRanks.columnCongr_sandwich hd he p.2 u.2 c (D.portChildMatch p u h)
    hcc hc (D.portChildRank_match p u h),
    LocalRanks.parentCongr_sandwich hd he p.2 u.2 hr (D.portParentRank_match p u h)] at hh
  exact hh
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Seams_InternalSeams
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Internal seam equations

Compatibility of the frames on adjacent original, reflected, and transverse
branches of an identified band.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression HomTransport
variable {F S V R A : Type} {arity : S → ℕ} [CommRing R] [CommRing A]
    (D : Diagram F S V arity) (φ : R →+* A)
    (g : (e : D.Generator) → (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) A)ˣ)
lemma trivialSides_seam_eq (s : S)
    (hp : g (.side ⟨s,none⟩)=1)
    (hc : ∀ i,g (.side ⟨s,some i⟩)=1)
    (hf : g (.frame s false)=g (.frame s true)) :
    (D.seamLeft s).eval φ g=(D.seamRight s).eval φ g := by
  have ha : (D.parentWord s).eval φ g=rebaseUnit (D.seamRank s) (g (.side ⟨s,none⟩)) :=
    Term.eval_cast_unit φ g (D.seamRank s) (D.sideWord ⟨s,none⟩)
  have ha' : (D.parentWord s).eval φ g=1 := by
    rw [ha]
    erw [hp,map_one]
    rfl
  have hc' (j : Fin (arity s)) : ((D.childWord s j).eval φ g)⁻¹=1 := by
    change (g (.side ⟨s,some j⟩))⁻¹=1
    rw [hc j,inv_one]
  have hb : blockUnit (D.childDim s) (fun j => ((D.childWord s j).eval φ g)⁻¹)=1 := by
    simp only [hc',blockUnit_one]
  simp only [seamLeft,seamRight,Term.eval,ha',hb,frameWord,Term.eval,hf]
  erw [one_mul,mul_one]
lemma trivialSides_seamHolds (s : S)
    (hp : g (.side ⟨s,none⟩)=1)
    (hc : ∀ i,g (.side ⟨s,some i⟩)=1)
    (hf : g (.frame s false)=g (.frame s true)) :
    SameFramedFlag (D.seamGrade s)
      (matrixUnitEquiv ((D.seamLeft s).eval φ g))
      (matrixUnitEquiv ((D.seamRight s).eval φ g)) := by
  rw [D.trivialSides_seam_eq φ g s hp hc hf]
  exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity)
lemma frameValues_eq_of_matched_ports (f : D.PortFrames (R:=R))
    (p u : LocalPort V D.ports.kind) (s : S) (b d : Bool)
    (hp : D.ports.attach p=(s,b)) (hu : D.ports.attach u=(s,d))
    (h : (D.ports.attach p).1=(D.ports.attach u).1)
    (hs : (f u).reindex (D.portColumnMatch p u h) (D.portParentMatch p u h)=f p) :
    D.frameValues f s b=D.frameValues f s d := by
  have hh := D.frameValues_match f p u h hs
  have aux {a c : S × Bool} (ha : a=(s,b)) (hc : c=(s,d))
      (he : a.1=c.1)
      (ht : rebaseUnit (congrArg D.seamDim he).symm
        (D.frameValues f c.1 c.2)=D.frameValues f a.1 a.2) :
      D.frameValues f s b=D.frameValues f s d := by
    subst a
    subst c
    simpa only [rebaseUnit_refl] using ht.symm
  exact aux hp hu h hh
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VariableGallery
open scoped Classical
open VertexTable
variable {l : ℕ} (kind : Fin (l+1) → Kind)
lemma negative_not_input (p : PortAt kind false) : p.val.2≠(kind p.val.1).input := by
  intro h
  have hp := p.property
  rw [h,(kind p.val.1).input_endpoint] at hp
  contradiction
lemma exposed_negative_not_output
    (p : PortAt kind false) (hi : p∉Set.range (internalMinus kind))
    (h0 : p≠output kind (Fin.last l)) : p.val.2≠(kind p.val.1).output := by
  intro hh
  have he : p=output kind p.val.1 := by
    apply Subtype.ext
    exact Sigma.ext rfl (heq_of_eq hh)
  have hvertex (v : Fin (l+1)) : output kind v=output kind (Fin.last l) ∨ output kind v∈Set.range (internalMinus kind) := by
    refine Fin.lastCases (Or.inl rfl) (fun j => ?_) v
    exact Or.inr ⟨j,rfl⟩
  rcases hvertex p.val.1 with hz|hz
  · exact h0 (he.trans hz)
  · exact hi (he ▸ hz)
end IntegralCharacterVarieties.OccurrenceIncidence.VariableGallery
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence MatrixExpression NamedBandGrades VertexTable
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
local notation "B" => D.ports.refinedBandForSeam q w.shape
variable (a : BandGraft.NegativeBranch
  (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
  (D.ports.refinedBandForSeam q w.shape))
omit [Finite V] in
lemma branchNeg_not_input : (a.val.val.val.2)≠((w.shape.atomicBand.kind (a.val.val.val.1))).input :=
  VariableGallery.negative_not_input (B).kind a.val.val
omit [Finite V] in
lemma branchNeg_not_output : (a.val.val.val.2)≠((w.shape.atomicBand.kind (a.val.val.val.1))).output := by
  apply VariableGallery.exposed_negative_not_output (B).kind a.val.val a.val.property
  intro hh
  exact a.property (Subtype.ext hh)
lemma branchNeg_childMatch : D.NegativeBranchChildrenMatch q w := by
  intro a
  change
    (C).portChildMatch ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩ ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩
      (branchNeg_same D q w a)=((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorChild (a.val.val.val.2)
  apply (C).portChildMatch_eq_of_enumeration
  intro c
  exact congrArg Fin.val (((w.shape.atomicBand.kind (a.val.val.val.1))).mirror_childEnumeration (a.val.val.val.2) c)
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence MatrixExpression NamedBandGrades VertexTable
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h)
local notation "C" => D.refinedCutDiagram q w.shape rfl w.rowRanks w.colRanks
local notation "B" => D.ports.refinedBandForSeam q w.shape
local notation "A" => D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)
variable (a : BandGraft.NegativeBranch
  (D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)) q
  (D.ports.refinedBandForSeam q w.shape))
variable (old : D.PortFrames (R:=K))
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
local notation "FF" => D.namedCutPortFrames q w old T
lemma branchNegFrameMatch : D.NegativeBranchFrameMatch q w a old T := by
  change
    ((FF) ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩).reindex
      ((C).portColumnMatch ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩ ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩ (D.branchNeg_same q w a))
      ((C).portParentMatch ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩ ⟨.inr (.inr (a.val.val.val.1)),((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorPort (a.val.val.val.2)⟩ (D.branchNeg_same q w a))=
      (FF) ⟨.inr (.inl (a.val.val.val.1)),(a.val.val.val.2)⟩
  exact (C).transported_portFrame_match _ _ (D.branchNeg_same q w a)
    (D.namedCut_orig_localRanks q w (a.val.val.val.1)) (D.namedCut_mirror_localRanks q w (a.val.val.val.1))
    (w.vertexFrames (a.val.val.val.1)) (w.mirrorVertexFrames T (a.val.val.val.1)) (((w.shape.atomicBand.kind (a.val.val.val.1))).mirrorChild (a.val.val.val.2))
    (D.branchNeg_childMatch q w a).symm
    (fun c => (w.shape.vertexAtoms (a.val.val.val.1)).rank_of_atoms (w.shape.vertexAtoms (a.val.val.val.1)).mirror
      ((w.shape.vertexAtoms (a.val.val.val.1)).mirror_atoms ⟨(a.val.val.val.2),some c⟩).symm)
    ((w.shape.vertexAtoms (a.val.val.val.1)).rank_of_atoms (w.shape.vertexAtoms (a.val.val.val.1)).mirror
      ((w.shape.vertexAtoms (a.val.val.val.1)).mirror_atoms ⟨(a.val.val.val.2),none⟩).symm)
    (w.transverse_frame_seam T (a.val.val.val.1) (a.val.val.val.2) (D.branchNeg_not_input q w a) (D.branchNeg_not_output q w a))
lemma branchNegFrameValues_eq : D.NegativeBranchFrameValuesAgree q w a old T := by
  change
    (C).frameValues (FF) (BandGraft.branchNegPlus (A) q (B) a) false=
    (C).frameValues (FF) (BandGraft.branchNegPlus (A) q (B) a) true
  exact (C).frameValues_eq_of_matched_ports (FF) _ _ _ false true
    (D.branchNeg_original_attach q w a) (D.branchNeg_mirror_attach q w a)
    (D.branchNeg_same q w a) (D.branchNegFrameMatch q w a old T)
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable TwoFlagBand NamedBandGrades
variable {F S V R : Type} {arity : S → ℕ} [CommRing R]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {r : ℕ} (d : RankShape (arity q) (arity q) r)
    (hp : D.rank (D.ports.facet ⟨q,none⟩)=r)
    (hc : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.row i))
    (hc' : ∀ i,D.rank (D.ports.facet ⟨q,some i⟩)=d.secondaryRank (.col i))
local notation "B" => D.ports.refinedBandForSeam q d
local notation "A" => D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q d)
variable (old : D.SideValues (R:=R))
    (J Y : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩))) (Fin (D.rank (D.ports.facet ⟨q,none⟩))) R)ˣ)
lemma refinedCutSideValues_branchNeg : D.NegativeBranchSideValuesTrivial q d hp hc hc' old J Y := by
  intro b i
  change
    D.refinedCutSideValues q d hp hc hc' old J Y
      ⟨BandGraft.branchNegPlus (A) q (B) b,i⟩=1
  exact graftSideValues_internal (A) (B).doublePatch (doubleDecoration (B).decoration) q
    ((B).patch.double_signatureMatch (B).decoration (B).patch_signatureMatch (B).shortFirst (B).shortLast)
    (fun i => by rw [(B).double_signature_plus]; cases i <;> rfl)
    (fun i => by rw [(B).double_signature_minus]; cases i <;> rfl)
    (D.ports.refinedRank q d D.rank) (D.cutOldSideValues q old J) (D.cutShortSideValues q Y)
    (.inr (.inr b)) i
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Seams_PortEquations
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Seam equations from port values

Identity side transports and equal port frames imply the framed seam equation.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression HomTransport

/-- Port values with trivial side transports and equal frames satisfy the seam equation. -/
lemma valuesFromPorts_trivialSides_seamHolds
    {F S V R K : Type} {arity : S → ℕ} [CommRing R] [CommRing K]
    (D : Diagram F S V arity) (φ : R →+* K)
    (frames : D.PortFrames (R:=K)) (side : D.SideValues (R:=K))
    (handle : D.HandleValues (R:=K)) (s : S)
    (hs : ∀ i : Option (Fin (arity s)), side ⟨s,i⟩=1)
    (hf : D.frameValues frames s false=D.frameValues frames s true) :
    SameFramedFlag (D.seamGrade s)
      (matrixUnitEquiv ((D.seamLeft s).eval φ (D.valuesFromPorts frames side handle)))
      (matrixUnitEquiv ((D.seamRight s).eval φ (D.valuesFromPorts frames side handle))) := by
  exact D.trivialSides_seamHolds φ (D.valuesFromPorts frames side handle) s
    (hs none) (fun i => hs (some i)) hf

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Seams_MarkedSeams
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Internal seams of a marked cut

Original, reflected, and transverse branches retain their framed seam equations
when the boundary enumeration is marked.
-/

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades HomTransport
variable {F S V K R : Type} {arity : S → ℕ} [Field K] [CommRing R]
    (D : Diagram F S V arity) (q : S) [Finite V]
    {f h : (((i : Fin (arity q)) × Fin (D.childDim q i)) → K) ≃ₗ[K]
      (Fin (D.rank (D.ports.facet ⟨q,none⟩)) → K)}
    (w : IdentifiedBand (D.childDim q) f h) (old : D.PortFrames (R:=K))
    (T : MatrixIso K (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))))
    (hproper : D.Proper) (hmax : ∀ f,D.rank f≤D.rank (D.ports.facet ⟨q,none⟩))
    (φ : R →+* K) (side : D.SideValues (R:=K))
    (J Y : (Matrix (Fin (D.rank (D.ports.facet ⟨q,none⟩)))
      (Fin (D.rank (D.ports.facet ⟨q,none⟩))) K)ˣ)
local notation "C" => D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax
local notation "FF" => D.markedCutFrames q w hproper hmax old T
local notation "B" => D.ports.refinedBandForSeam q w.shape
local notation "A" => D.ports.mapFacet (Sum.inl : F → D.ports.RefinedBandFacet q w.shape)

lemma markedNegativeBranch_seamHolds : D.MarkedNegativeBranchSeams q w old T hproper hmax φ side J Y := by
  intro handle k
  have hs := D.refinedCutSideValues_branchNeg q w.shape rfl w.rowRanks w.colRanks side J Y
  unfold NegativeBranchSideValuesTrivial at hs
  have hi := D.branchNegFrameValues_eq q w k old T
  unfold NegativeBranchFrameValuesAgree at hi
  have hf := (D.marked_frameValues q w.shape rfl w.rowRanks w.colRanks hproper hmax
      (D.namedCutPortFrames q w old T) (BandGraft.branchNegPlus (A) q (B) k) false).trans
    (hi.trans (D.marked_frameValues q w.shape rfl w.rowRanks w.colRanks hproper hmax
      (D.namedCutPortFrames q w old T) (BandGraft.branchNegPlus (A) q (B) k) true).symm)
  have result := (C).valuesFromPorts_trivialSides_seamHolds φ (FF)
    (D.refinedCutSideValues q w.shape rfl w.rowRanks w.colRanks side J Y) handle
    (BandGraft.branchNegPlus (A) q (B) k) (hs k) hf
  exact result

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Seams_AllSeams
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Framed flags at every seam of a marked cut

The first, last, reflected, internal, and inherited seams satisfy their
framed flag equations.
-/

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
local notation "oldSides" => markedCutOriginalSideValues (D := D) (g := g)

local notation "Y" => markedCutInnerTransport (D := D) (q := q) (g := g) (J := J) (T := T)

lemma markedCut_negativeSeams_oai : D.MarkedCutNegativeSeams q g J w T hproper hmax φ := by
  intro handle a
  have result := D.markedNegativeBranch_seamHolds q w (D.portFrame g) T hproper hmax φ
    (oldSides) J (Y) handle a
  exact result

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_negativeSeams_oai := @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_negativeSeams_oai
