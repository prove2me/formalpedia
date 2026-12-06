-- Prove2me | solution 1 for ssc_ham_boundary_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:41.624652+00:00
-- url     : https://prove2.me/submissions/a1733986-e5cf-48e5-a986-229e706c45d2

import Definitions.hex_52.hex_20.Def_SscHamCompression
import Theorems.hex_d3.hex_96.Thm_ssc_ham_boundary_support
import Theorems.hex_d1.hex_2e.Thm_ssc_ham_compressed_connectivity
open Ssc Ssc.HamCuts

private theorem reroot {V : Type*} (x y : V) (E : EdgeRelation V) (h : Connected x E) : Connected y E :=
  fun z=>.trans _ _ _ (.symm _ _ (h y)) (h z)

private theorem labels {V U : Type*} (p : U→V) (R : EdgeRelation V) :
    ∃ color : U→U, ∀ x y, color x=color y ↔ boundaryOn p R x y := by
  classical
  let s : Setoid U := ⟨boundaryOn p R,⟨fun _=>.refl _,fun h=>.symm _ _ h,fun h k=>.trans _ _ _ h k⟩⟩
  let c (u : U) := (Quotient.mk s u).out
  refine ⟨c,fun x y=>⟨?_,?_⟩⟩
  · intro eq
    apply Quotient.exact (s:=s)
    calc
      Quotient.mk s x = Quotient.mk s (c x) := (Quotient.out_eq _).symm
      _ = Quotient.mk s (c y) := congrArg _ eq
      _ = Quotient.mk s y := Quotient.out_eq _
  · intro h
    exact congrArg Quotient.out (Quotient.sound (s:=s) h)

private theorem supported {m n : ℕ} (src dst : Fin m → Fin n) (S T : Finset (Fin m))
    (tails : T.image src=S.image src) (heads : T.image dst=S.image dst) :
    embedRelation Subtype.val (localArcs src dst (terminals src dst S) T)=arcRelation src dst T := by
  funext x y
  apply propext
  constructor
  · rintro ⟨a,b,e,rfl,rfl⟩; exact e
  · rintro ⟨k,hk,rfl,rfl⟩
    have a : src k∈S.image src := tails ▸ Finset.mem_image_of_mem src hk
    have b : dst k∈S.image dst := heads ▸ Finset.mem_image_of_mem dst hk
    exact ⟨⟨_,Finset.mem_union_left _ a⟩,⟨_,Finset.mem_union_right _ b⟩,⟨k,hk,rfl,rfl⟩,rfl,rfl⟩

theorem solution {m n : ℕ} (src dst : Fin m → Fin n) (root : Fin n) (G S : Finset (Fin m))
    (a : terminals src dst S) : BoundaryMinimum src dst root G S ↔
    Valid src dst G S ∧ ∃ c : terminals src dst S → terminals src dst S, boundaryTest src dst G S a c := by
  classical
  let U := terminals src dst S
  let p : U → Fin n := Subtype.val
  let localE := localArcs src dst U
  have bridge (R : EdgeRelation (Fin n)) (touch : touches p R) (T : Finset (Fin m)) (st : T.image src=S.image src)
      (dt : T.image dst=S.image dst) (c : U→U) (labels : ∀ x y, c x=c y ↔ boundaryOn p R x y) :
      Connected root (joined (arcRelation src dst T) R) ↔ Connected a (joined (localE T) (fun x y=>c x=c y)) := by
    have eq : (fun x y=>c x=c y) = boundaryOn p R := funext fun x=>funext fun y=>propext (labels x y)
    rw [eq]
    have same := ssc_ham_compressed_connectivity p a (localE T) R touch
    rw [show embedRelation p (localE T)=arcRelation src dst T from supported src dst S T st dt] at same
    exact ⟨fun h=>same.mp (reroot root _ _ h),fun h=>reroot _ root _ (same.mpr h)⟩
  constructor
  · rintro ⟨v,R,h,best⟩
    have lift : embedRelation p (localE S)=arcRelation src dst S := supported src dst S S rfl rfl
    have touch := ssc_ham_boundary_support p a (localE S) R (lift.symm ▸ reroot root (p a) _ h)
    obtain ⟨c,lbl⟩ := labels p R
    refine ⟨v,c,(bridge R touch S rfl rfl c lbl).mp h,?_⟩
    intro T tv st dt joinedT
    exact best T tv st dt ((bridge R touch T st dt c lbl).mpr joinedT)
  · rintro ⟨v,c,h,best⟩
    let color (x : Fin n) := if hx : x∈U then c ⟨x,hx⟩ else c a
    let R : EdgeRelation (Fin n) := fun x y=>color x=color y
    have val (u : U) : color (p u)=c u := by simp [p,color,u.property]
    have cls (x y : Fin n) : Relation.EqvGen R x y ↔ color x=color y := by
      refine ⟨fun h=>?_,fun h=>.rel _ _ h⟩
      induction h with
      | rel _ _ e => exact e
      | refl => rfl
      | symm _ _ _ e => exact e.symm
      | trans _ _ _ _ _ e f => exact e.trans f
    have touch : touches p R := by
      intro x
      by_cases hx : x∈U
      · exact ⟨⟨x,hx⟩,.refl _⟩
      · exact ⟨a,(cls _ _).mpr (by simp [val,color,hx])⟩
    have lbl (x y) : c x=c y ↔ boundaryOn p R x y := by
      change _ ↔ Relation.EqvGen R (p x) (p y)
      rw [cls,val,val]
    refine ⟨v,R,(bridge R touch S rfl rfl c lbl).mpr h,?_⟩
    intro T tv st dt connected
    exact best T tv st dt ((bridge R touch T st dt c lbl).mp connected)
