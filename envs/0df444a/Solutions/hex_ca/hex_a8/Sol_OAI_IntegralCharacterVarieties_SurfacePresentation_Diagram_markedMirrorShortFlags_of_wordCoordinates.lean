-- Prove2me | solution 1 for OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedMirrorShortFlags_of_wordCoordinates
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T18:33:48.924329+00:00
-- url     : https://prove2.me/submissions/aed1d39c-21e9-4624-b18f-7c2d57c2f9ea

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
import Definitions.hex_88.hex_a2.Def_OAIQ529CVS014
import Definitions.hex_ca.hex_8b.Def_OAIQ529CVS015
import Theorems.hex_35.hex_81.Thm_OAI_IntegralCharacterVarieties_NamedBandGrades_IdentifiedBand_firstFrame_holds

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_Flags
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.NamedBandGrades.grade_section _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Split flags and their matrix equations, following *Integral points on character varieties of curves*. -/

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties
open scoped Classical Matrix

lemma filteredMatrixStabilizer_iff {R : Type*} [CommRing R] {α β : Type*}
    [Fintype β] (a : α → ℕ) (b : β → ℕ) (M : Matrix α β R) :
    M ∈ filteredMatrixStabilizer a b ↔
      ∀ k q, q ∈ coordinatePrefix R b (k+1) →
        M *ᵥ q ∈ coordinatePrefix R a k := by
  constructor
  · intro hM k q hq i hi
    apply Finset.sum_eq_zero
    intro j _
    change M i j * q j = 0
    by_cases h : b j ≤ a i
    · rw [hM i j h,zero_mul]
    · rw [hq j (by omega),mul_zero]
  · intro hM i j hij
    have hq : Pi.single j (1:R) ∈ coordinatePrefix R b (b j+1) := by
      intro t ht
      have hne : t ≠ j := by intro H; subst t; omega
      exact Pi.single_eq_of_ne hne _
    have H := hM (b j) (Pi.single j 1) hq i hij
    simpa [Matrix.mulVec_single,Matrix.col] using H


end IntegralCharacterVarieties
namespace IntegralCharacterVarieties
open scoped Classical
variable {R : Type*} [CommRing R] {α : Type*} (a : α → ℕ)

/-- The strict-upper criterion is valid over every full coefficient ring. -/
theorem sameCoordinateFlag_iff_lowering (e : (α → R) ≃ₗ[R] (α → R)) :
    SameCoordinateFlag a e ↔ ∀ k v, v ∈ coordinatePrefix R a (k+1) →
      e v-v ∈ coordinatePrefix R a k := by
  constructor
  · rintro ⟨hF,hG⟩ k v hv i hi
    have hev : e v ∈ coordinatePrefix R a (k+1) := by
      rw [← hF (k+1)]
      exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
    change e v i-v i=0
    by_cases he : a i=k
    · have hg := congrFun (hG k v hv) ⟨i,he⟩
      exact sub_eq_zero.mpr hg
    · have hki : k+1 ≤ a i := by omega
      rw [hev i hki,hv i hki,sub_self]
  · intro h
    have hforward : ∀ k v, v ∈ coordinatePrefix R a k → e v ∈ coordinatePrefix R a k := by
      intro k v hv
      cases k with
      | zero =>
        rw [prefix_zero_eq_bot] at hv ⊢
        have hv0 : v=0 := hv
        simp only [hv0,map_zero,Submodule.mem_bot]
      | succ k =>
        have hh := h k v hv
        have hh' := prefix_mono a (Nat.le_succ k) hh
        simpa only [sub_add_cancel] using (coordinatePrefix R a (k+1)).add_mem hh' hv
    constructor
    · intro k
      induction k with
      | zero => simp [prefix_zero_eq_bot]
      | succ k ih =>
        apply le_antisymm
        · rintro _ ⟨v,hv,rfl⟩
          exact hforward (k+1) v hv
        · intro v hv
          have hd := h k v hv
          rw [← ih] at hd
          rcases Submodule.mem_map.mp hd with ⟨u,hu,heu⟩
          apply Submodule.mem_map.mpr
          refine ⟨v-u,(coordinatePrefix R a (k+1)).sub_mem hv (prefix_mono a (Nat.le_succ k) hu),?_⟩
          simp only [map_sub]
          change e v-e u=v
          change e u=e v-v at heu
          rw [heu]
          abel
    · intro k v hv
      ext i
      have hh := h k v hv i.val (le_of_eq i.property.symm)
      exact sub_eq_zero.mp hh

variable {V : Type*} [AddCommGroup V] [Module R V]

lemma sameFramedFlag_iff (e f : (α → R) ≃ₗ[R] V) :
    SameFramedFlag a e f ↔ SameCoordinateFlag a (e.trans f.symm) := by
  constructor
  · rintro ⟨hF,hG⟩
    constructor
    · intro k
      apply le_antisymm
      · rintro _ ⟨v,hv,rfl⟩
        have he : e v ∈ framedPrefix a e k := Submodule.mem_map.mpr ⟨v,hv,rfl⟩
        rw [hF k] at he
        rcases Submodule.mem_map.mp he with ⟨w,hw,hew⟩
        change f.symm (e v) ∈ coordinatePrefix R a k
        change f w=e v at hew
        rw [← hew,LinearEquiv.symm_apply_apply]
        exact hw
      · intro v hv
        have hf : f v ∈ framedPrefix a f k := Submodule.mem_map.mpr ⟨v,hv,rfl⟩
        rw [← hF k] at hf
        rcases Submodule.mem_map.mp hf with ⟨w,hw,hew⟩
        apply Submodule.mem_map.mpr
        refine ⟨w,hw,?_⟩
        change f.symm (e w)=v
        change e w=f v at hew
        rw [hew,LinearEquiv.symm_apply_apply]
    · intro k v hv
      have hg := hG k (e v) (Submodule.mem_map.mpr ⟨v,hv,rfl⟩)
      simpa only [framedGrade,LinearMap.comp_apply,LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply] using hg.symm
  · rintro ⟨hF,hG⟩
    constructor
    · intro k
      apply le_antisymm
      · rintro _ ⟨v,hv,rfl⟩
        have hh : (e.trans f.symm) v ∈ coordinatePrefix R a k := by
          rw [← hF k]
          exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
        exact Submodule.mem_map.mpr ⟨(e.trans f.symm) v,hh,by simp⟩
      · rintro _ ⟨v,hv,rfl⟩
        rw [← hF k] at hv
        rcases Submodule.mem_map.mp hv with ⟨w,hw,hew⟩
        exact Submodule.mem_map.mpr ⟨w,hw,by simpa only [LinearEquiv.coe_coe,
          LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply] using congrArg f hew⟩
    · rintro k _ ⟨v,hv,rfl⟩
      simpa only [framedGrade,LinearMap.comp_apply,LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply] using (hG k v hv).symm

end IntegralCharacterVarieties
open scoped Classical Matrix

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_SurfacePresentation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties
open scoped Classical Matrix

namespace MatrixIso
variable {R : Type*} [CommRing R]
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Identified-flag equality, in matrix coordinates without equating or forgetting any of its named fibers. -/
theorem sameFramedFlag_iff (a : α → ℕ) (x y : MatrixIso R α β) :
    SameFramedFlag a x.linearEquiv y.linearEquiv ↔
      ∀ i j, a j ≤ a i → (y.inv*x.val) i j=(1 : Matrix α α R) i j := by
  rw [IntegralCharacterVarieties.sameFramedFlag_iff,sameCoordinateFlag_iff_lowering]
  have hM := filteredMatrixStabilizer_iff a a (y.inv*x.val-1)
  have hact : ∀ v : α → R,
      (y.inv*x.val-1) *ᵥ v=(x.linearEquiv.trans y.linearEquiv.symm) v-v := by
    intro v
    rw [Matrix.sub_mulVec,Matrix.one_mulVec]
    congr 1
    exact (Matrix.mulVec_mulVec _ _ _).symm
  simp only [hact] at hM
  rw [← hM]
  change (∀ i j, a j ≤ a i → (y.inv*x.val) i j-(1 : Matrix α α R) i j=0) ↔ _
  simp only [sub_eq_zero]

end MatrixIso
end IntegralCharacterVarieties

namespace IntegralCharacterVarieties
open scoped Classical Matrix

attribute [instance] FlagComparison.sourceFinite FlagComparison.targetFinite

end IntegralCharacterVarieties

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_RoutedFamilies
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.attach_portAt _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.portAt_arity _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.portAt_signature _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_minus_mirror _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_minus_original _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_minus_short _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_plus_mirror _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_plus_original _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_plus_short _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortWiring.sum_wire_left _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortWiring.sum_wire_right _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData.mirror_atoms _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.map_children _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.map_portColor _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.mirror_color _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.mirror_signature _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirror_arity _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirror_endpoint _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirror_mirror _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.afterGrade_middle _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.afterGrade_prefix _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.afterGrade_suffix _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.beforeGrade_middle _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.beforeGrade_prefix _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.beforeGrade_suffix _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.doubleAssembly_color _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.doubleSignature_left _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.doubleSignature_right _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.graftPerm_apply _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.mirrorPortAt_arity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
variable {F : Type}

/-- No lower facet, even a repeated one, can be mistaken for the fresh parent in any permitted passage, split, or merge table. -/
lemma Kind.fresh_color_none (k : Kind) (d : k.SecondaryNames F)
    (z : (p : k.table.Port) × Option (k.table.Child p)) :
    (k.freshDecoration d).color z=none ↔ z=⟨k.input,none⟩ ∨ z=⟨k.output,none⟩ := by
  cases k with
  | passage m t =>
    rcases z with ⟨p,c⟩
    cases p <;> cases c with
    | none => simp [Kind.freshDecoration,passageDecoration,Kind.input,Kind.output]
    | some j => exact ⟨fun h => (by cases h), fun h => by rcases h with h|h <;> cases h⟩
  | splitting a b c r =>
    cases r <;> rcases z with ⟨p,z⟩ <;> cases p <;> cases z with
    | none => first
      | exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
      | exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
      | exact ⟨fun h => (by cases h), fun h => by rcases h with h|h <;> cases h⟩
    | some j =>
      first
      | exact ⟨fun h => (by cases h), fun h => by rcases h with h|h <;> cases h⟩
      | (rcases j with j|j|j <;>
          exact ⟨fun h => (by cases h), fun h => by rcases h with h|h <;> cases h⟩)
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Cutting_FreshGallery
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.portAt_arity _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_minus_mirror _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_minus_original _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_minus_short _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_plus_mirror _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_plus_original _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortPatch.double_plus_short _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortWiring.sum_wire_left _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortWiring.sum_wire_right _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData.mirror_atoms _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.map_children _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.map_portColor _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.mirror_color _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Decoration.mirror_signature _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirror_arity _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirror_endpoint _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirror_mirror _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.afterGrade_middle _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.afterGrade_prefix _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.afterGrade_suffix _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.beforeGrade_middle _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.beforeGrade_prefix _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.beforeGrade_suffix _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand.doubleAssembly_color _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.doubleSignature_left _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.doubleSignature_right _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.graftPerm_apply _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.mirrorPortAt_arity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Ranked galleries with fresh parents

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical

variable {F : Type} {N : ℕ} {r : F → ℕ}

namespace OrderedWalk
variable {a b c : List (Option F)}

lemma fresh_cons (s : OrderedStep none a b) (w : OrderedWalk none b c)
    (hs : ∃ d : s.kind.SecondaryNames F, s.decoration = s.kind.freshDecoration d)
    (hw : w.Fresh) : (w.cons s).Fresh := by
  rcases w with ⟨l,state,vertex,first,last⟩
  subst b
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact hs
  · exact hw i

lemma fresh_headIdentity (a : List F) (w : OrderedWalk none (a.map some) b)
    (hw : w.Fresh) : w.headIdentity.Fresh := by
  apply fresh_cons _ _ ?_ hw
  refine ⟨(fun j => a.get (Fin.cast (List.length_map ..) j)), ?_⟩
  change passageDecoration .continuation none (a.map some).get = _
  simp only [Kind.freshDecoration]
  congr 1
  funext j
  simp [List.get_eq_getElem]

lemma realize_fresh (a : List F) (w : OrderedWalk none (a.map some) b)
    (hw : w.Fresh) :
    ∀ v, ∃ d : (w.realize.kind v).SecondaryNames F,
      w.realize.decoration v = (w.realize.kind v).freshDecoration d :=
  w.fresh_headIdentity a hw
end OrderedWalk

namespace RankedChain
lemma walk_fresh {a b : List (Option F)}
    (p : RankedChain (freshRank N r) none a b) (hp : p.Fresh) :
    p.forget.walk.Fresh := by
  induction p with
  | refl a => intro j; exact Fin.elim0 j
  | step s hs p ih => exact OrderedWalk.fresh_cons s p.forget.walk hp.1 (ih hp.2)
end RankedChain

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_VertexFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R]
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma reindex_trans {α' β' γ' : Type*} [Fintype α'] [Fintype β'] [Fintype γ']
    (x : MatrixIso R α β) (y : MatrixIso R β γ)
    (a : α' ≃ α) (b : β' ≃ β) (c : γ' ≃ γ) :
    (x.trans y).reindex a c=(x.reindex a b).trans (y.reindex b c) := by
  apply ext <;> simp only [trans,reindex,Matrix.submatrix_mul_equiv]

end IntegralCharacterVarieties.MatrixIso

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Cutting_AtomicFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Frames from labeled atoms

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
open scoped Classical
namespace AtomicData
variable {k : Kind} {A : Type*} (D : AtomicData k A)

variable [Fintype A]

lemma atom_injective (z : (p : k.table.Port) × Option (k.table.Child p)) :
    Function.Injective (D.atom z) := Subtype.val_injective.comp (D.enum z).symm.injective

lemma atom_port (p : k.table.Port) (i : D.localRanks.Columns p) :
    D.atom ⟨p,none⟩ (D.portEquiv p i)=D.atom ⟨p,some i.1⟩ i.2 := by
  change ((D.enum ⟨p,none⟩).symm ((D.enum ⟨p,none⟩)
    (D.flatten p ⟨i.1,(D.enum ⟨p,some i.1⟩).symm i.2⟩))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

end AtomicData
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Cutting_AtomicGallery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Atom-conserving galleries associated with a common refinement of two flags.

This formalizes the band reconstruction for filtered surface local systems in
*Integral points on character varieties of curves*.
-/

noncomputable section
namespace IntegralCharacterVarieties.TwoFlagBand
open scoped Classical
open OccurrenceIncidence.VertexTable
namespace RankShape
variable {n m r : ℕ} (d : RankShape n m r)

lemma atomicBand_fresh (v) : ∃ s : (d.atomicBand.kind v).SecondaryNames (Secondary n m),
    d.atomicBand.decoration v=(d.atomicBand.kind v).freshDecoration s :=
  d.atomicChain.forget.walk.realize_fresh (List.ofFn Secondary.row)
    (d.atomicChain.walk_fresh d.weighted_band.choose_spec.1) v

end RankShape
end IntegralCharacterVarieties.TwoFlagBand
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_BoundaryFrames
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R]
variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

lemma bases_reindex (x : MatrixIso R α β) (C : MatrixIso R α α)
    (P : MatrixIso R β β) (e : γ ≃ α) (f : δ ≃ β) :
    ((C.symm.trans x).trans P).reindex e f=
      ((C.reindex e e).symm.trans (x.reindex e f)).trans (P.reindex f f) := by
  rw [reindex_trans _ P e f f,reindex_trans _ x e e f]
  rfl

end IntegralCharacterVarieties.MatrixIso

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Foundation_VertexGauge
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.MatrixIso.block_symm _root_.OAI.IntegralCharacterVarieties.MatrixIso.symm_symm_eq _root_.OAI.IntegralCharacterVarieties.MatrixIso.trans_symm_eq _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_block _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_inv _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_mul _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_toUnit _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped Classical Matrix

namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R]

lemma finite_basis_transport {I : Type*} (r : I → ℕ)
    (G : (i : I) → MatrixIso R (Fin (r i)) (Fin (r i)))
    (i j : I) (a b : ℕ) (ha : a=r i) (hb : b=r j) (hij : i=j) (hab : a=b) :
    ((G j).reindex (finCongr hb) (finCongr hb)).reindex (finCongr hab) (finCongr hab)=
      (G i).reindex (finCongr ha) (finCongr ha) := by
  subst j
  subst b
  simp only [finCongr_refl,reindex_refl_eq]

end IntegralCharacterVarieties.MatrixIso

namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R]

lemma block_reindex_sigma {I J : Type*} [Fintype I] [Fintype J]
    {a : I → Type*} {b : J → Type*} [∀ i,Fintype (a i)] [∀ j,Fintype (b j)]
    (e : J ≃ I) (f : ∀ j,b j ≃ a (e j)) (w : ∀ i,MatrixIso R (a i) (a i)) :
    (block w).reindex (Equiv.sigmaCongr e f) (Equiv.sigmaCongr e f)=
      block (fun j => (w (e j)).reindex (f j) (f j)) := by
  apply ext <;> ext ⟨i,x⟩ ⟨j,y⟩
  all_goals
    by_cases h : i=j
    · subst j
      simp [block,reindex,Matrix.blockDiagonal',Equiv.sigmaCongr]
    · have he : e i≠e j := fun hij => h (e.injective hij)
      simp [block,reindex,Matrix.blockDiagonal',Equiv.sigmaCongr,h,he]

end IntegralCharacterVarieties.MatrixIso

end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_GradeMaps
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades
open scoped Classical
variable {R V α β : Type*} [CommRing R] [AddCommGroup V] [Module R V]

lemma grade_sumGrades (a : α → ℕ) (b : β → ℕ)
    (q : (k : ℕ) → ({i // a i=k} → R) ≃ₗ[R] ({i // b i=k} → R)) (k : ℕ) (v : α → R) :
    coordinateGrade R b k (sumGrades a b q v)=q k (coordinateGrade R a k v) := by
  ext i
  rcases i with ⟨i,hi⟩
  subst k
  rfl

lemma prefix_sumGrades (a : α → ℕ) (b : β → ℕ)
    (q : (k : ℕ) → ({i // a i=k} → R) ≃ₗ[R] ({i // b i=k} → R)) (k : ℕ) :
    (coordinatePrefix R a k).map (sumGrades a b q).toLinearMap=coordinatePrefix R b k := by
  have hh (a : α → ℕ) (b : β → ℕ)
      (q : (k : ℕ) → ({i // a i=k} → R) ≃ₗ[R] ({i // b i=k} → R))
      (v : α → R) (hv : v∈coordinatePrefix R a k) :
      sumGrades a b q v∈coordinatePrefix R b k := by
    intro i hi
    have hz : coordinateGrade R a (b i) v=0 := by
      ext j
      exact hv j.val (j.property.symm ▸ hi)
    have he := congrFun (grade_sumGrades a b q (b i) v) ⟨i,rfl⟩
    rw [hz,map_zero] at he
    exact he
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact hh a b q v hv
  · intro v hv
    let w := sumGrades b a (fun k => (q k).symm) v
    have hw : w∈coordinatePrefix R a k := by
      intro i hi
      have hz : coordinateGrade R b (a i) v=0 := by
        ext j
        exact hv j.val (j.property.symm ▸ hi)
      have he := congrFun (grade_sumGrades b a (fun k => (q k).symm) (a i) v) ⟨i,rfl⟩
      rw [hz,map_zero] at he
      exact he
    refine ⟨w,hw,?_⟩
    ext i
    have he := congrFun (grade_sumGrades a b q (b i) w) ⟨i,rfl⟩
    rw [show coordinateGrade R a (b i) w=(q (b i)).symm (coordinateGrade R b (b i) v) from
      grade_sumGrades b a (fun k => (q k).symm) (b i) v,
      LinearEquiv.apply_symm_apply] at he
    exact he

lemma sumGrades_symm (a : α → ℕ) (b : β → ℕ)
    (q : (k : ℕ) → ({i // a i=k} → R) ≃ₗ[R] ({i // b i=k} → R)) :
    (sumGrades a b q).symm=sumGrades b a (fun k => (q k).symm) := by
  ext v i
  rfl

/-- Convert named grade maps to full seam frames by a block-diagonal correction over the coefficient
ring. -/
theorem namedFrame_holds (a : α → ℕ) (b : β → ℕ)
    (e : (α → R) ≃ₗ[R] V) (f : (β → R) ≃ₗ[R] V)
    (q : (k : ℕ) → ({i // a i=k} → R) ≃ₗ[R] ({i // b i=k} → R))
    (hp : ∀ k,framedPrefix a e k=framedPrefix b f k)
    (hg : ∀ k v,v∈framedPrefix a e (k+1) → q k (framedGrade a e k v)=framedGrade b f k v) :
    SameFramedFlag b ((sumGrades a b q).symm.trans e) f := by
  have hp' (k : ℕ) : framedPrefix b ((sumGrades a b q).symm.trans e) k=framedPrefix a e k := by
    change (coordinatePrefix R b k).map (e.toLinearMap.comp (sumGrades a b q).symm.toLinearMap)=_
    rw [Submodule.map_comp,sumGrades_symm,prefix_sumGrades]
    rfl
  refine ⟨fun k => (hp' k).trans (hp k),?_⟩
  intro k v hv
  rw [hp'] at hv
  change coordinateGrade R b k (sumGrades a b q (e.symm v))=framedGrade b f k v
  rw [grade_sumGrades]
  exact hg k v hv
end IntegralCharacterVarieties.NamedBandGrades
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_BandGauges
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData
open scoped Classical
variable {A : Type} [Fintype A] {k l : Kind} (D : AtomicData k A) (E : AtomicData l A)

lemma atom_cast_other {z w} (h : D.atoms z=E.atoms w) (hr : D.rank z=E.rank w)
    (i : Fin (D.rank z)) : E.atom w (finCongr hr i)=D.atom z i := by
  have aux (s t : Set A) (h : s=t)
      (hr : Fintype.card {a // a∈s}=Fintype.card {a // a∈t})
      (i : Fin (Fintype.card {a // a∈s})) :
      ((Fintype.equivFin {a // a∈t}).symm (finCongr hr i)).val=
        ((Fintype.equivFin {a // a∈s}).symm i).val := by
    subst t
    rfl
  exact aux _ _ h hr i

lemma portEquiv_seam (p : k.table.Port) (q : l.table.Port)
    (c : k.table.Child p ≃ l.table.Child q)
    (hp : D.atoms ⟨p,none⟩=E.atoms ⟨q,none⟩)
    (hc : ∀ a,D.atoms ⟨p,some a⟩=E.atoms ⟨q,some (c a)⟩) :
    (D.portEquiv p).trans (finCongr (D.rank_of_atoms E hp))=
      (D.seamColumns E p q c hc).trans (E.portEquiv q) := by
  ext i : 1
  apply E.atom_injective ⟨q,none⟩
  exact (D.atom_cast_other E hp (D.rank_of_atoms E hp) (D.portEquiv p i)).trans
    ((D.atom_port p i).trans
      ((D.atom_cast_other E (hc i.1) _ i.2).symm.trans
        (E.atom_port q (D.seamColumns E p q c hc i)).symm))

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData
end

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData
open scoped Classical
variable {A R : Type} [Fintype A] [CommRing R] {k l : Kind}
  (D : AtomicData k A) (E : AtomicData l A)
lemma frame_reindex (p : k.table.Port) (q : l.table.Port)
    (c : k.table.Child p ≃ l.table.Child q)
    (hp : D.atoms ⟨p,none⟩=E.atoms ⟨q,none⟩)
    (hc : ∀ a,D.atoms ⟨p,some a⟩=E.atoms ⟨q,some (c a)⟩) :
    (E.frame q (R:=R)).reindex (D.seamColumns E p q c hc)
      (finCongr (D.rank_of_atoms E hp))=D.frame p := by
  change (MatrixIso.congr _).reindex _ _=MatrixIso.congr _
  rw [MatrixIso.congr_reindex]
  apply congrArg (fun e => MatrixIso.congr (R:=R) e)
  ext i : 1
  apply (finCongr (D.rank_of_atoms E hp)).injective
  exact ((finCongr (D.rank_of_atoms E hp)).apply_symm_apply
    ((E.portEquiv q) ((D.seamColumns E p q c hc) i))).trans
      (congrArg (fun e => e i) (D.portEquiv_seam E p q c hp hc)).symm

end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_Endpoints
attribute [-simp] _root_.OAI.IntegralCharacterVarieties.MatrixIso.block_symm _root_.OAI.IntegralCharacterVarieties.MatrixIso.symm_symm_eq _root_.OAI.IntegralCharacterVarieties.MatrixIso.trans_symm_eq _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_block _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_inv _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_mul _root_.OAI.IntegralCharacterVarieties.MatrixIso.unit_toUnit _root_.OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly.bandCut_fin_transport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)

lemma basis_at_color (v : Fin (w.shape.atomicBand.length+1))
    (p : (w.shape.atomicBand.kind v).table.Port)
    (a : Option ((w.shape.atomicBand.kind v).table.Child p))
    (c : Option (Secondary n n)) (hc : (w.shape.atomicBand.decoration v).color ⟨p,a⟩=c)
    (hr : (w.shape.vertexAtoms v).rank ⟨p,a⟩=freshRank r w.shape.secondaryRank c) :
    ((w.vertexBases v).basis p a).reindex (finCongr hr).symm (finCongr hr).symm=w.colorGauge c := by
  have hh := MatrixIso.finite_basis_transport (freshRank r w.shape.secondaryRank) w.colorGauge
    c ((w.shape.atomicBand.decoration v).color ⟨p,a⟩)
    (freshRank r w.shape.secondaryRank c) ((w.shape.vertexAtoms v).rank ⟨p,a⟩)
    rfl (w.shape.vertexAtoms_rank v ⟨p,a⟩) hc.symm hr.symm
  change (((w.colorGauge ((w.shape.atomicBand.decoration v).color ⟨p,a⟩)).reindex
    (finCongr (w.shape.vertexAtoms_rank v ⟨p,a⟩))
    (finCongr (w.shape.vertexAtoms_rank v ⟨p,a⟩))).reindex
    (finCongr hr.symm) (finCongr hr.symm))=w.colorGauge c
  simpa only [finCongr_refl,MatrixIso.reindex_refl_eq] using hh

end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R : Type*} [CommRing R]
lemma linearEquiv_block {ι : Type*} [Fintype ι] {a b : ι → Type*}
    [∀ i,Fintype (a i)] [∀ i,Fintype (b i)]
    (f : ∀ i,MatrixIso R (a i) (b i)) (x : ((i : ι) × a i) → R) (i : ι) (j : b i) :
    (block f).linearEquiv x ⟨i,j⟩=(f i).linearEquiv (fun t => x ⟨i,t⟩) j := by
  change ∑ t,Matrix.blockDiagonal' (fun i => (f i).val) ⟨i,j⟩ t*x t=_
  rw [Fintype.sum_sigma]
  simp [Matrix.blockDiagonal',MatrixIso.linearEquiv,Matrix.toLin'_apply,Matrix.mulVec,dotProduct]
end IntegralCharacterVarieties.MatrixIso
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData
open scoped Classical
variable {R A : Type} [CommRing R] [Fintype A] {k : Kind}
    (D : AtomicData k A) (G : D.localRanks.CoherentBases (R:=R))
lemma reframe_inverse (p : k.table.Port) (v : D.localRanks.Parent p → R)
    (c : k.table.Child p) (i : Fin (D.rank ⟨p,some c⟩)) :
    (G.reframe D.frame p).linearEquiv.symm v ⟨c,i⟩=
      (G.basis p (some c)).linearEquiv
        (fun j => (G.basis p none).linearEquiv.symm v (D.portEquiv p ⟨c,j⟩)) i := by
  rw [LocalRanks.CoherentBases.reframe,MatrixIso.linearEquiv_trans_symm_apply,
    MatrixIso.linearEquiv_trans_symm_apply]
  change (MatrixIso.block (fun a => G.basis p (some a))).linearEquiv _ ⟨c,i⟩=_
  refine (MatrixIso.linearEquiv_block (fun a => G.basis p (some a))
    ((D.frame p).linearEquiv.symm ((G.basis p none).linearEquiv.symm v)) c i).trans ?_
  apply congrArg (fun x => (G.basis p (some c)).linearEquiv x i)
  funext j
  exact MatrixIso.linearEquiv_congr_symm_apply _ _ _
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData
end

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical
variable {R : Type} [CommRing R] {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
lemma linearEquiv_reindex_symm (f : MatrixIso R α β) (a : γ ≃ α) (b : δ ≃ β)
    (x : δ → R) (j : γ) :
    (f.reindex a b).linearEquiv.symm x j=f.linearEquiv.symm (fun i => x (b.symm i)) (a j) :=
  linearEquiv_reindex f.symm b a x j
end IntegralCharacterVarieties.MatrixIso
namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)

lemma fiberEnum_atom (v : Fin (w.shape.atomicBand.length+1)) (z)
    (c : Option (Secondary n n)) (hc : (w.shape.atomicBand.decoration v).color z=c)
    (hr : (w.shape.vertexAtoms v).rank z=freshRank r w.shape.secondaryRank c)
    (i : Fin ((w.shape.vertexAtoms v).rank z)) :
    ((w.fiberEnum c).symm (finCongr hr i)).val=(w.shape.vertexAtoms v).atom z i := by
  subst c
  change ((Fintype.equivFin _).symm
    ((finCongr (w.shape.card_facetAtoms _)).symm (finCongr hr i))).val=_
  rfl

lemma parentGauge_inverse (v : Fin r → K) (i : Fin r) :
    w.parentGauge.symm v i=w.frame.symm v ((w.fiberEnum none).symm i).val := rfl

end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical
variable {R : Type} [CommRing R] {α β : Type} [Fintype α] [Fintype β]
lemma apply_of_reindex (u : MatrixIso R α α) (v : MatrixIso R β β) (e : α ≃ β)
    (h : u.reindex e.symm e.symm=v) (x : α → R) (i : α) :
    u.linearEquiv x i=v.linearEquiv (fun j => x (e.symm j)) (e i) := by
  have hh := congrArg (fun M : MatrixIso R β β =>
    M.linearEquiv (fun j => x (e.symm j)) (e i)) h
  simpa only [linearEquiv_reindex,Equiv.symm_symm,Equiv.symm_apply_apply] using hh
lemma symm_apply_of_reindex (u : MatrixIso R α α) (v : MatrixIso R β β) (e : α ≃ β)
    (h : u.reindex e.symm e.symm=v) (x : α → R) (i : α) :
    u.linearEquiv.symm x i=v.linearEquiv.symm (fun j => x (e.symm j)) (e i) := by
  have hh := congrArg (fun M : MatrixIso R β β =>
    M.linearEquiv.symm (fun j => x (e.symm j)) (e i)) h
  simpa only [linearEquiv_reindex_symm,Equiv.symm_symm,Equiv.symm_apply_apply] using hh
end IntegralCharacterVarieties.MatrixIso
end

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)

lemma colGauge_apply (i : Fin n) (v : Fin (w.shape.secondaryRank (.col i)) → K) (j : Fin (s i)) :
    w.colGauge i v (finCongr (w.colRanks i) j)=
      w.col i.val (fun a => v (w.fiberEnum (some (.col i)) ((w.colFiberEquiv i).symm a)))
        ⟨⟨i,j⟩,rfl⟩ := by
  change w.col i.val (fun a => v (w.fiberEnum (some (.col i)) ((w.colFiberEquiv i).symm a)))
    ((sigmaGradeEquiv s i).symm ((finCongr (w.colRanks i)).symm (finCongr (w.colRanks i) j)))=_
  rw [Equiv.symm_apply_apply]
  rfl
end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)
lemma last_parent_inverse (v : Fin r → K)
    (j : Fin ((w.shape.vertexAtoms (Fin.last w.shape.atomicBand.length)).rank ⟨(w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output,none⟩)) :
    ((w.vertexBases (Fin.last w.shape.atomicBand.length)).basis (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output none).linearEquiv.symm
      (fun j => v (finCongr w.lastParent_rank j)) j=
      w.frame.symm v ((w.shape.vertexAtoms (Fin.last w.shape.atomicBand.length)).atom ⟨(w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output,none⟩ j) := by
  erw [MatrixIso.symm_apply_of_reindex _ _ (finCongr w.lastParent_rank)
    (w.basis_at_color (Fin.last w.shape.atomicBand.length) _ none none w.shape.atomicBand.output_parent w.lastParent_rank)]
  simp only [Equiv.apply_symm_apply,colorGauge]
  erw [MatrixIso.linearEquiv_ofLinearEquiv]
  change w.parentGauge.symm v (finCongr w.lastParent_rank j)=_
  rw [w.parentGauge_inverse]
  exact congrArg (w.frame.symm v)
    (w.fiberEnum_atom (Fin.last w.shape.atomicBand.length) _ none w.shape.atomicBand.output_parent w.lastParent_rank j)

lemma last_frame_inverse (v : Fin r → K)
    (c : (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).table.Child (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output)
    (i : Fin ((w.shape.vertexAtoms (Fin.last w.shape.atomicBand.length)).rank ⟨(w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output,some c⟩)) :
    w.lastFrame.symm v (w.lastColumns ⟨c,i⟩)=
      w.col (w.lastChild c).val
        (fun a => w.frame.symm v a.val)
        ⟨w.lastColumns ⟨c,i⟩,rfl⟩ := by
  change ((w.vertexFrames (Fin.last w.shape.atomicBand.length) _).reindex _ _).linearEquiv.symm v _=_
  erw [MatrixIso.linearEquiv_reindex_symm,Equiv.symm_apply_apply]
  change ((w.vertexBases (Fin.last w.shape.atomicBand.length)).reframe (w.shape.vertexAtoms (Fin.last w.shape.atomicBand.length)).frame _).linearEquiv.symm _ ⟨c,i⟩=_
  erw [AtomicData.reframe_inverse]
  have hin (j) := w.last_parent_inverse v ((w.shape.vertexAtoms (Fin.last w.shape.atomicBand.length)).portEquiv _ ⟨c,j⟩)
  have hf : (fun j => ((w.vertexBases (Fin.last w.shape.atomicBand.length)).basis (w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output none).linearEquiv.symm
    (fun j => v (finCongr w.lastParent_rank j)) ((w.shape.vertexAtoms (Fin.last w.shape.atomicBand.length)).portEquiv _ ⟨c,j⟩))=
    (fun j => w.frame.symm v ((w.shape.vertexAtoms (Fin.last w.shape.atomicBand.length)).atom ⟨(w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output,some c⟩ j)) := by
    funext j
    exact (hin j).trans (congrArg (w.frame.symm v) ((w.shape.vertexAtoms (Fin.last w.shape.atomicBand.length)).atom_port _ ⟨c,j⟩))
  erw [hf]
  erw [MatrixIso.apply_of_reindex _ _ (finCongr
    ((w.shape.vertexAtoms_rank (Fin.last w.shape.atomicBand.length) _).trans (congrArg (freshRank r w.shape.secondaryRank)
      (w.lastChild_color c))))
    (w.basis_at_color (Fin.last w.shape.atomicBand.length) _ (some c) (some (.col (w.lastChild c))) (w.lastChild_color c) _)]
  change (MatrixIso.ofLinearEquiv (w.colGauge (w.lastChild c))).linearEquiv _ _=_
  erw [MatrixIso.linearEquiv_ofLinearEquiv]
  rw [show (finCongr ((w.shape.vertexAtoms_rank (Fin.last w.shape.atomicBand.length) _).trans
      (congrArg (freshRank r w.shape.secondaryRank) (w.lastChild_color c))) i)=
    finCongr (w.colRanks (w.lastChild c)) (finCongr (w.lastChild_rank c) i) from rfl]
  erw [w.colGauge_apply]
  apply congrArg (fun z => w.col (w.lastChild c).val z ⟨w.lastColumns ⟨c,i⟩,rfl⟩)
  funext a
  apply congrArg (w.frame.symm v)
  have hh := w.fiberEnum_atom (Fin.last w.shape.atomicBand.length) ⟨(w.shape.atomicBand.kind (Fin.last w.shape.atomicBand.length)).output,some c⟩
    (some (.col (w.lastChild c))) (w.lastChild_color c)
    ((w.shape.vertexAtoms_rank (Fin.last w.shape.atomicBand.length) _).trans (congrArg (freshRank r w.shape.secondaryRank)
      (w.lastChild_color c)))
    ((finCongr ((w.shape.vertexAtoms_rank (Fin.last w.shape.atomicBand.length) _).trans (congrArg (freshRank r w.shape.secondaryRank)
      (w.lastChild_color c)))).symm
        (w.fiberEnum (some (.col (w.lastChild c))) ((w.colFiberEquiv (w.lastChild c)).symm a)))
  simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply] at hh
  exact hh.symm

lemma lastFrame_eq : w.lastFrame=
    (sumGrades (colGrade w.shape) (fun i : (i : Fin n) × Fin (s i) => i.1.val) w.col).symm.trans w.frame := by
  have he : w.lastFrame.symm=
      ((sumGrades (colGrade w.shape) (fun i : (i : Fin n) × Fin (s i) => i.1.val) w.col).symm.trans w.frame).symm := by
    ext v j
    obtain ⟨⟨c,i⟩,rfl⟩ := w.lastColumns.surjective j
    exact w.last_frame_inverse v c i
  exact congrArg LinearEquiv.symm he

/-- The last gallery frame preserves the named quotient maps of the original frame. -/
theorem lastFrame_holds : SameFramedFlag (fun i : (i : Fin n) × Fin (s i) => i.1.val)
    w.lastFrame h := by
  rw [w.lastFrame_eq]
  exact namedFrame_holds _ _ w.frame h w.col w.colPrefix w.colNamed

end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_Mirror
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)

lemma mirrorColor_eq (T : MatrixIso K (Fin r) (Fin r))
    (c : Option (Secondary n n)) (hc : c≠none) : w.mirrorColorGauge T c=w.colorGauge c := by
  cases c with
  | none => exact (hc rfl).elim
  | some c => rfl

lemma child_color_ne (v : Fin (w.shape.atomicBand.length+1))
    (p : (w.shape.atomicBand.kind v).table.Port) (a : (w.shape.atomicBand.kind v).table.Child p) :
    (w.shape.atomicBand.decoration v).color ⟨p,some a⟩≠none := by
  obtain ⟨d,hd⟩ := w.shape.atomicBand_fresh v
  intro hh
  have he : ((w.shape.atomicBand.kind v).freshDecoration d).color ⟨p,some a⟩=none := hd ▸ hh
  rcases ((w.shape.atomicBand.kind v).fresh_color_none d _).mp he with hh|hh <;> cases hh

lemma mirror_basis (T : MatrixIso K (Fin r) (Fin r))
    (v : Fin (w.shape.atomicBand.length+1)) (z)
    (hz : (w.shape.atomicBand.decoration v).color z≠none) :
    ((w.mirrorVertexBases T v).basis ((w.shape.atomicBand.kind v).mirrorEnd z).1
      ((w.shape.atomicBand.kind v).mirrorEnd z).2).reindex
        (finCongr ((w.shape.vertexAtoms v).mirror.rank_of_atoms (w.shape.vertexAtoms v)
          ((w.shape.vertexAtoms v).mirror_atoms z))).symm
        (finCongr ((w.shape.vertexAtoms v).mirror.rank_of_atoms (w.shape.vertexAtoms v)
          ((w.shape.vertexAtoms v).mirror_atoms z))).symm =
      (w.vertexBases v).basis z.1 z.2 := by
  let e := (w.shape.atomicBand.kind v).mirrorEnd
  let c := (w.shape.atomicBand.decoration v).color z
  let c' := (w.shape.atomicBand.decoration v).color (e.symm (e z))
  have he : c'=c := congrArg (w.shape.atomicBand.decoration v).color (e.symm_apply_apply z)
  have hn : c'≠none := fun h => hz (he.symm.trans h)
  have hm := w.mirrorColor_eq T c' hn
  have hr := (w.shape.vertexAtoms v).mirror.rank_of_atoms (w.shape.vertexAtoms v)
    ((w.shape.vertexAtoms v).mirror_atoms z)
  have hh := MatrixIso.finite_basis_transport (freshRank r w.shape.secondaryRank) w.colorGauge
    c c' ((w.shape.vertexAtoms v).rank z) ((w.shape.vertexAtoms v).mirror.rank (e z))
    (w.shape.vertexAtoms_rank v z) (w.shape.vertexAtoms_rank v (e.symm (e z))) he.symm hr.symm
  exact (congrArg (fun g => (g.reindex
    (finCongr (w.shape.vertexAtoms_rank v (e.symm (e z))))
    (finCongr (w.shape.vertexAtoms_rank v (e.symm (e z))))).reindex
    (finCongr hr.symm) (finCongr hr.symm)) hm).trans hh

end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_NamedSeams
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R α β α' β' : Type*} [CommRing R] [Fintype α] [Fintype β]
  [Fintype α'] [Fintype β']
lemma sameFramedFlag_reindex (a : α → ℕ) (x y : MatrixIso R α β)
    (e : α' ≃ α) (f : β' ≃ β)
    (h : SameFramedFlag a x.linearEquiv y.linearEquiv) :
    SameFramedFlag (fun i => a (e i)) (x.reindex e f).linearEquiv (y.reindex e f).linearEquiv := by
  rw [sameFramedFlag_iff] at h ⊢
  intro i j hij
  change (y.inv.submatrix e f * x.val.submatrix f e) i j = _
  rw [Matrix.submatrix_mul_equiv]
  change (y.inv*x.val) (e i) (e j)=_
  rw [h (e i) (e j) hij]
  exact congrFun (congrFun (Matrix.submatrix_one_equiv e) i) j
end IntegralCharacterVarieties.MatrixIso
end

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R α β α' β' : Type*} [CommRing R] [Fintype α] [Fintype β]
  [Fintype α'] [Fintype β']
lemma sameFramedFlag_reindex_iff (a : α → ℕ) (x y : MatrixIso R α β)
    (e : α' ≃ α) (f : β' ≃ β) :
    SameFramedFlag (fun i => a (e i)) (x.reindex e f).linearEquiv
      (y.reindex e f).linearEquiv ↔ SameFramedFlag a x.linearEquiv y.linearEquiv := by
  constructor
  · intro h
    rw [sameFramedFlag_iff] at h ⊢
    intro i j hij
    have hh := h (e.symm i) (e.symm j) (by simpa only [Equiv.apply_symm_apply] using hij)
    change (y.inv.submatrix e f * x.val.submatrix f e) (e.symm i) (e.symm j)=_ at hh
    rw [Matrix.submatrix_mul_equiv] at hh
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply,
      Matrix.one_apply,Equiv.symm_apply_eq,Equiv.apply_symm_apply] using hh
  · exact sameFramedFlag_reindex a x y e f
end IntegralCharacterVarieties.MatrixIso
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
namespace IntegralCharacterVarieties
variable {R V W α : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] {a : α → ℕ}
namespace SameFramedFlag
variable {f g h : (α → R) ≃ₗ[R] V}
lemma symm (hf : SameFramedFlag a f g) : SameFramedFlag a g f := by
  refine ⟨fun k => (hf.1 k).symm,?_⟩
  intro k v hv
  rw [← hf.1 (k+1)] at hv
  exact (hf.2 k v hv).symm
lemma trans (hf : SameFramedFlag a f g) (hg : SameFramedFlag a g h) : SameFramedFlag a f h := by
  refine ⟨fun k => (hf.1 k).trans (hg.1 k),?_⟩
  intro k v hv
  exact (hf.2 k v hv).trans (hg.2 k v ((hf.1 (k+1)) ▸ hv))
/-- Parent transport preserves the named grade maps. -/
lemma postcompose (hf : SameFramedFlag a f g) (e : V ≃ₗ[R] W) :
    SameFramedFlag a (f.trans e) (g.trans e) := by
  constructor
  · intro k
    change (coordinatePrefix R a k).map (e.toLinearMap.comp f.toLinearMap)=
      (coordinatePrefix R a k).map (e.toLinearMap.comp g.toLinearMap)
    rw [Submodule.map_comp,Submodule.map_comp]
    exact congrArg (fun U : Submodule R V => U.map e.toLinearMap) (hf.1 k)
  · intro k v hv
    change v∈(coordinatePrefix R a (k+1)).map (e.toLinearMap.comp f.toLinearMap) at hv
    rw [Submodule.map_comp] at hv
    rcases hv with ⟨u,hu,rfl⟩
    change coordinateGrade R a k (f.symm (e.symm (e u)))=
      coordinateGrade R a k (g.symm (e.symm (e u)))
    rw [LinearEquiv.symm_apply_apply]
    exact hf.2 k u hu
end SameFramedFlag
end IntegralCharacterVarieties
end

noncomputable section
namespace IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData
open scoped Classical
variable {A R : Type} [Fintype A] [CommRing R] {k l : Kind}
  (D : AtomicData k A) (E : AtomicData l A)
lemma reframe_seam_post (G : D.localRanks.CoherentBases (R:=R))
    (H : E.localRanks.CoherentBases (R:=R))
    (p : k.table.Port) (q : l.table.Port)
    (c : k.table.Child p ≃ l.table.Child q)
    (hp : D.atoms ⟨p,none⟩=E.atoms ⟨q,none⟩)
    (hc : ∀ a,D.atoms ⟨p,some a⟩=E.atoms ⟨q,some (c a)⟩)
    (Z : MatrixIso R (D.localRanks.Parent p) (D.localRanks.Parent p))
    (hg : (H.basis q none).reindex (finCongr (D.rank_of_atoms E hp))
      (finCongr (D.rank_of_atoms E hp))=(G.basis p none).trans Z)
    (hh : ∀ a,(H.basis q (some (c a))).reindex (finCongr (D.rank_of_atoms E (hc a)))
      (finCongr (D.rank_of_atoms E (hc a)))=G.basis p (some a)) :
    (H.reframe E.frame q).reindex (D.seamColumns E p q c hc)
      (finCongr (D.rank_of_atoms E hp))=(G.reframe D.frame p).trans Z := by
  have hb : (H.columns q).reindex (D.seamColumns E p q c hc)
      (D.seamColumns E p q c hc)=G.columns p := by
    change (MatrixIso.block _).reindex (Equiv.sigmaCongr _ _) (Equiv.sigmaCongr _ _)=_
    rw [MatrixIso.block_reindex_sigma]
    exact congrArg MatrixIso.block (funext hh)
  change ((H.columns q).symm.trans (E.frame q) |>.trans (H.basis q none)).reindex _ _=_
  rw [MatrixIso.bases_reindex,hb,D.frame_reindex E p q c hp hc,hg]
  exact (MatrixIso.trans_assoc _ _ _).symm
end IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData

namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)
lemma mirror_basis_at_color (T : MatrixIso K (Fin r) (Fin r))
    (v : Fin (w.shape.atomicBand.length+1)) (z)
    (c : Option (Secondary n n)) (hc : (w.shape.atomicBand.decoration v).color z=c)
    (hr : (w.shape.vertexAtoms v).rank z=freshRank r w.shape.secondaryRank c) :
    ((w.mirrorVertexBases T v).basis ((w.shape.atomicBand.kind v).mirrorEnd z).1
      ((w.shape.atomicBand.kind v).mirrorEnd z).2).reindex
        (finCongr ((w.shape.vertexAtoms v).mirror.rank_of_atoms (w.shape.vertexAtoms v)
          ((w.shape.vertexAtoms v).mirror_atoms z) |>.trans hr)).symm
        (finCongr ((w.shape.vertexAtoms v).mirror.rank_of_atoms (w.shape.vertexAtoms v)
          ((w.shape.vertexAtoms v).mirror_atoms z) |>.trans hr)).symm =
      w.mirrorColorGauge T c := by
  let e := (w.shape.atomicBand.kind v).mirrorEnd
  have he : (w.shape.atomicBand.decoration v).color (e.symm (e z))=c :=
    (congrArg (w.shape.atomicBand.decoration v).color (e.symm_apply_apply z)).trans hc
  have hh := MatrixIso.finite_basis_transport (freshRank r w.shape.secondaryRank) (w.mirrorColorGauge T)
    c ((w.shape.atomicBand.decoration v).color (e.symm (e z)))
    (freshRank r w.shape.secondaryRank c) ((w.shape.vertexAtoms v).mirror.rank (e z))
    rfl (w.shape.vertexAtoms_rank v (e.symm (e z))) he.symm
    (((w.shape.vertexAtoms v).mirror.rank_of_atoms (w.shape.vertexAtoms v)
      ((w.shape.vertexAtoms v).mirror_atoms z)).trans hr).symm
  simp only [finCongr_refl,MatrixIso.reindex_refl_eq] at hh
  exact hh

lemma mirror_principal_basis (T : MatrixIso K (Fin r) (Fin r))
    (v : Fin (w.shape.atomicBand.length+1)) (p : (w.shape.atomicBand.kind v).table.Port)
    (hp : (w.shape.atomicBand.decoration v).color ⟨p,none⟩=none)
    (hr : (w.shape.vertexAtoms v).rank ⟨p,none⟩=r) :
    ((w.mirrorVertexBases T v).basis ((w.shape.atomicBand.kind v).mirrorPort p) none).reindex
      (finCongr ((w.shape.vertexAtoms v).rank_of_atoms (w.shape.vertexAtoms v).mirror
        ((w.shape.vertexAtoms v).mirror_atoms ⟨p,none⟩).symm))
      (finCongr ((w.shape.vertexAtoms v).rank_of_atoms (w.shape.vertexAtoms v).mirror
        ((w.shape.vertexAtoms v).mirror_atoms ⟨p,none⟩).symm))=
      ((w.vertexBases v).basis p none).trans
        (T.symm.reindex (finCongr hr) (finCongr hr)) := by
  have hm := w.mirror_basis_at_color T v ⟨p,none⟩ none hp hr
  have ho := w.basis_at_color v p none none hp hr
  have hh := congrArg (fun g : MatrixIso K (Fin r) (Fin r) =>
      g.reindex (finCongr hr) (finCongr hr)) hm
  have ho' := congrArg (fun g : MatrixIso K (Fin r) (Fin r) =>
      g.reindex (finCongr hr) (finCongr hr)) ho
  change (w.vertexBases v).basis p none=
    (w.colorGauge none).reindex (finCongr hr) (finCongr hr) at ho'
  change _=(w.colorGauge none |>.trans T.symm).reindex (finCongr hr) (finCongr hr) at hh
  erw [MatrixIso.reindex_trans _ _ (finCongr hr) (finCongr hr) (finCongr hr),←ho'] at hh
  exact hh

lemma mirror_principal_frame (T : MatrixIso K (Fin r) (Fin r))
    (v : Fin (w.shape.atomicBand.length+1)) (p : (w.shape.atomicBand.kind v).table.Port)
    (hp : (w.shape.atomicBand.decoration v).color ⟨p,none⟩=none)
    (hr : (w.shape.vertexAtoms v).rank ⟨p,none⟩=r) :
    (w.mirrorVertexFrames T v ((w.shape.atomicBand.kind v).mirrorPort p)).reindex
      ((w.shape.vertexAtoms v).seamColumns (w.shape.vertexAtoms v).mirror p
        ((w.shape.atomicBand.kind v).mirrorPort p) ((w.shape.atomicBand.kind v).mirrorChild p)
        (fun a => ((w.shape.vertexAtoms v).mirror_atoms ⟨p,some a⟩).symm))
      (finCongr ((w.shape.vertexAtoms v).rank_of_atoms (w.shape.vertexAtoms v).mirror
        ((w.shape.vertexAtoms v).mirror_atoms ⟨p,none⟩).symm))=
      (w.vertexFrames v p).trans (T.symm.reindex (finCongr hr) (finCongr hr)) := by
  apply (w.shape.vertexAtoms v).reframe_seam_post (w.shape.vertexAtoms v).mirror
    (w.vertexBases v) (w.mirrorVertexBases T v) p ((w.shape.atomicBand.kind v).mirrorPort p)
    ((w.shape.atomicBand.kind v).mirrorChild p)
    ((w.shape.vertexAtoms v).mirror_atoms ⟨p,none⟩).symm
    (fun a => ((w.shape.vertexAtoms v).mirror_atoms ⟨p,some a⟩).symm)
  · exact w.mirror_principal_basis T v p hp hr
  · intro a
    exact w.mirror_basis T v ⟨p,some a⟩ (w.child_color_ne v p a)

lemma mirror_canonical_frame (T : MatrixIso K (Fin r) (Fin r))
    (v : Fin (w.shape.atomicBand.length+1)) (p : (w.shape.atomicBand.kind v).table.Port)
    (hp : (w.shape.atomicBand.decoration v).color ⟨p,none⟩=none)
    (hr : (w.shape.vertexAtoms v).rank ⟨p,none⟩=r)
    {A : Type} [Fintype A] (e : A ≃ (w.shape.vertexAtoms v).localRanks.Columns p) :
    ((w.mirrorAlignedFrame T v p).reindex e (finCongr hr).symm).linearEquiv=
      (((w.vertexFrames v p).reindex e (finCongr hr).symm).linearEquiv).trans T.symm.linearEquiv := by
  have hh : w.mirrorAlignedFrame T v p=(w.vertexFrames v p).trans
      (T.symm.reindex (finCongr hr) (finCongr hr)) := w.mirror_principal_frame T v p hp hr
  erw [hh,MatrixIso.reindex_trans _ _ e (finCongr hr).symm (finCongr hr).symm]
  ext v i
  exact congrFun (MatrixIso.linearEquiv_trans_apply _ _ v) i

lemma mirrorFirstFrame_eq (T : MatrixIso K (Fin r) (Fin r)) :
    w.mirrorFirstFrame T=w.firstFrame.trans T.symm.linearEquiv :=
  w.mirror_canonical_frame T 0 _ w.shape.atomicBand.input_parent w.firstParent_rank w.firstColumns.symm

lemma mirrorLastFrame_eq (T : MatrixIso K (Fin r) (Fin r)) :
    w.mirrorLastFrame T=w.lastFrame.trans T.symm.linearEquiv :=
  w.mirror_canonical_frame T (Fin.last _) _ w.shape.atomicBand.output_parent w.lastParent_rank w.lastColumns.symm

lemma mirrorFirstFrame_holds (T : MatrixIso K (Fin r) (Fin r)) :
    SameFramedFlag (fun i : (i : Fin n) × Fin (s i) => i.1.val)
      (w.mirrorFirstFrame T) (f.trans T.symm.linearEquiv) := by
  rw [w.mirrorFirstFrame_eq]
  exact w.firstFrame_holds.postcompose T.symm.linearEquiv

lemma mirrorLastFrame_holds (T : MatrixIso K (Fin r) (Fin r)) :
    SameFramedFlag (fun i : (i : Fin n) × Fin (s i) => i.1.val)
      (w.mirrorLastFrame T) (h.trans T.symm.linearEquiv) := by
  rw [w.mirrorLastFrame_eq]
  exact w.lastFrame_holds.postcompose T.symm.linearEquiv
end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

noncomputable section
namespace IntegralCharacterVarieties.NamedBandGrades
open scoped Classical
variable {K : Type} [Field K] {n r : ℕ} (s : Fin n → ℕ)
variable (f g : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K))
    (P J : (Fin r → K) ≃ₗ[K] (Fin r → K))
    (T : MatrixIso K (Fin r) (Fin r))
    (U : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (((i : Fin n) × Fin (s i)) → K))
variable (w : IdentifiedBand s f ((f.trans P).trans J.symm))

lemma cutInner_after_mirror :
    (f.trans T.symm.linearEquiv).trans (cutInnerLinear (r:=r) P J T)=
      ((f.trans P).trans J.symm).trans T.symm.linearEquiv := by
  ext v i
  change T.symm.linearEquiv (J.symm (P (T.linearEquiv (T.symm.linearEquiv (f v))))) i=_
  have he (x : Fin r → K) : T.linearEquiv (T.symm.linearEquiv x)=x := by
    exact T.linearEquiv.apply_symm_apply x
  rw [he]
  rfl

/-- The mirror wraps in the opposite direction with principal basis T⁻¹. -/
lemma cut_short_mirror : SameFramedFlag (fun i : ((i : Fin n) × Fin (s i)) => i.1.val)
    ((w.mirrorFirstFrame T).trans (cutInnerLinear (r:=r) P J T)) (w.mirrorLastFrame T) := by
  have hf := (w.mirrorFirstFrame_holds T).postcompose (cutInnerLinear (r:=r) P J T)
  rw [cutInner_after_mirror s f P J T] at hf
  exact hf.trans (w.mirrorLastFrame_holds T).symm
end IntegralCharacterVarieties.NamedBandGrades
end

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R α β α' β' : Type*} [CommRing R] [Fintype α] [Fintype β]
    [Fintype α'] [Fintype β']
lemma sameFramedFlag_of_coordinates (a : α → ℕ) (x y : MatrixIso R α β)
    (e : α' ≃ α) (f : β' ≃ β) (a' : α' → ℕ)
    (x' y' : (α' → R) ≃ₗ[R] (β' → R))
    (ha : ∀ i,a (e i)=a' i)
    (hx : (x.reindex e f).linearEquiv=x')
    (hy : (y.reindex e f).linearEquiv=y')
    (hh : SameFramedFlag a' x' y') :
    SameFramedFlag a x.linearEquiv y.linearEquiv := by
  apply (sameFramedFlag_reindex_iff a x y e f).mp
  rw [hx,hy,show (fun i=>a (e i))=a' from funext ha]
  exact hh
end IntegralCharacterVarieties.MatrixIso
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_SeamFactors
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open MatrixExpression HomTransport
variable {F S V R K : Type} {arity : S → ℕ} [CommRing R] [Field K]
    (D : Diagram F S V arity) (s : S) (φ : R →+* K)
    (g : (e : D.Generator) →
      (Matrix (Fin (D.generatorRank e)) (Fin (D.generatorRank e)) K)ˣ)
    {α β : Type} [Fintype α] [Fintype β]

/-- Common coordinates for the two complete seam words determine their framed flag equation. -/
lemma seamHolds_of_wordCoordinates
    (e : α ≃ Fin (D.seamDim s)) (f : β ≃ Fin (D.seamDim s))
    (a : α → ℕ) (x y : (α → K) ≃ₗ[K] (β → K))
    (ha : ∀ i,D.seamGrade s (e i)=a i)
    (hx : ((MatrixIso.unit ((D.seamLeft s).eval φ g)).reindex e f).linearEquiv=x)
    (hy : ((MatrixIso.unit ((D.seamRight s).eval φ g)).reindex e f).linearEquiv=y)
    (hh : SameFramedFlag a x y) :
    SameFramedFlag (D.seamGrade s)
      (matrixUnitEquiv ((D.seamLeft s).eval φ g))
      (matrixUnitEquiv ((D.seamRight s).eval φ g)) := by
  exact MatrixIso.sameFramedFlag_of_coordinates (D.seamGrade s)
    (MatrixIso.unit ((D.seamLeft s).eval φ g))
    (MatrixIso.unit ((D.seamRight s).eval φ g)) e f a x y ha hx hy hh

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

section
-- module Solutions.OAIQ529_CVS.CharacterVarieties_Frames_MirrorSeams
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
local notation "C" => D.refinedMarkedDiagram q w.shape rfl w.rowRanks w.colRanks hproper hmax


lemma markedMirrorShortFlags_of_wordCoordinates_oai
    (ha : D.MarkedMirrorGrade q g J w hproper hmax)
    (hl : D.MirrorLeftWordCoordinates q g J w T hproper hmax φ)
    (hr : D.MirrorRightWordCoordinates q g J w T hproper hmax φ) :
    D.MarkedMirrorShortFlags q g J w T hproper hmax φ := by
  unfold MarkedMirrorShortFlags
  intro hh
  unfold MarkedMirrorGrade at ha
  unfold MirrorLeftWordCoordinates at hl
  unfold MirrorRightWordCoordinates at hr
  have hband0 := NamedBandGrades.cut_short_mirror (D.childDim q)
    (D.namedSeamFrame q (g (.frame q false))) (D.namedParentLinear q g)
    (MatrixIso.unit J).linearEquiv T w
  have hband : SameFramedFlag
      (fun i : (i : Fin (arity q)) × Fin (D.childDim q i) => i.1.val)
      ((w.mirrorFirstFrame T).trans
        (cutInnerLinear (D.namedParentLinear q g) (MatrixIso.unit J).linearEquiv T))
      ((LinearEquiv.refl K (((i : Fin (arity q)) × Fin (D.childDim q i)) → K)).trans
        (w.mirrorLastFrame T)) := by
    simp only [LinearEquiv.refl_trans]
    convert! hband0 using 1
    all_goals try with_reducible_and_instances rfl
  apply (C).seamHolds_of_wordCoordinates (D.cutShortSeam q w.shape true) φ
    (mirrorShortGeneratorValues (D := D) (q := q) (g := g) (J := J) (w := w)
        (T := T) (hproper := hproper) (hmax := hmax) (handle := hh))
    (D.markedMirrorColumns q g J w hproper hmax) (D.markedMirrorRows q g J w hproper hmax)
    (fun i : (i : Fin (arity q)) × Fin (D.childDim q i) => i.1.val)
    ((w.mirrorFirstFrame T).trans
      (cutInnerLinear (D.namedParentLinear q g) (MatrixIso.unit J).linearEquiv T))
    ((LinearEquiv.refl K (((i : Fin (arity q)) × Fin (D.childDim q i)) → K)).trans
      (w.mirrorLastFrame T))
  · exact ha
  · exact hl hh
  · exact hr hh
  · exact hband

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end

theorem solution : type_of% @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedMirrorShortFlags_of_wordCoordinates_oai := @OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedMirrorShortFlags_of_wordCoordinates_oai
