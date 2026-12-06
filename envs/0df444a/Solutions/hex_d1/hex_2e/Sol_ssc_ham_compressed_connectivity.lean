-- Prove2me | solution 1 for ssc_ham_compressed_connectivity
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:01.679242+00:00
-- url     : https://prove2.me/submissions/2372ec40-cc14-48a0-a4dd-6dbefb2967a6

import Definitions.hex_52.hex_20.Def_SscHamCompression

open Ssc Ssc.HamCuts

private theorem mapPath {A B : Type*} {E : EdgeRelation A} {F : EdgeRelation B} (f : A→B)
    (h : ∀ x y, E x y → Relation.EqvGen F (f x) (f y)) {x y : A} (p : Relation.EqvGen E x y) :
    Relation.EqvGen F (f x) (f y) := by
  induction p with
  | rel x y e => exact h x y e
  | refl => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h k => exact .trans _ _ _ h k

theorem solution {U V : Type*} (p : U→V) (a : U) (E : EdgeRelation U) (R : EdgeRelation V)
    (full : touches p R) :
    Connected (p a) (joined (embedRelation p E) R) ↔ Connected a (joined E (boundaryOn p R)) := by
  let A := joined E (boundaryOn p R)
  let B := joined (embedRelation p E) R
  choose rep walk using full
  have enter (u v : U) (r : Relation.EqvGen R (p u) (p v)) : Relation.EqvGen A u v := .rel _ _ (Or.inr r)
  have viaR {x y} (h : Relation.EqvGen R x y) : Relation.EqvGen B x y :=
    Relation.EqvGen.mono (r:=R) (p:=B) (fun _ _ e=>Or.inr e) _ _ h
  constructor
  · intro con u
    have liftEdge (x y) (b : B x y) : Relation.EqvGen A (rep x) (rep y) := by
      rcases b with ⟨i,j,edge,rfl,rfl⟩ | b
      · exact .trans _ _ _ (enter _ _ (walk (p i))) (.trans _ _ _ (.rel _ _ (Or.inl edge))
          (.symm _ _ (enter _ _ (walk (p j)))))
      · exact enter _ _ (.trans _ _ _ (walk x) (.trans _ _ _ (.rel _ _ b) (.symm _ _ (walk y))))
    exact .trans _ _ _ (.symm _ _ (enter _ _ (walk (p a)))) (.trans _ _ _
      (mapPath rep liftEdge (con (p u))) (enter _ _ (walk (p u))))
  · intro con v
    have liftEdge (x y) (b : A x y) : Relation.EqvGen B (p x) (p y) := by
      rcases b with edge | b
      · exact .rel _ _ (Or.inl ⟨x,y,edge,rfl,rfl⟩)
      · exact viaR b
    exact .trans _ _ _ (mapPath p liftEdge (con (rep v))) (viaR (walk v))
