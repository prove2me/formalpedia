-- Prove2me | solution 1 for ssc_ham_boundary_support
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:01.550345+00:00
-- url     : https://prove2.me/submissions/2bb9767b-338a-41f0-a298-51ebeb922cb7

import Definitions.hex_52.hex_20.Def_SscHamCompression

open Ssc Ssc.HamCuts

theorem solution {U V : Type*} (p : U→V) (a : U) (E : EdgeRelation U) (R : EdgeRelation V)
    (h : Connected (p a) (joined (embedRelation p E) R)) : touches p R := by
  let P := fun y => ∃ u, Relation.EqvGen R (p u) y
  have respected {x y} (walk : Relation.EqvGen (joined (embedRelation p E) R) x y) : P x ↔ P y := by
    induction walk with
    | rel x y e =>
      rcases e with ⟨u,v,_,rfl,rfl⟩ | e
      · exact ⟨fun _ => ⟨v,.refl _⟩, fun _ => ⟨u,.refl _⟩⟩
      · exact ⟨fun ⟨i,q⟩=>⟨i,.trans _ _ _ q (.rel _ _ e)⟩,
          fun ⟨i,q⟩=>⟨i,.trans _ _ _ q (.symm _ _ (.rel _ _ e))⟩⟩
    | refl => exact Iff.rfl
    | symm _ _ _ z => exact z.symm
    | trans _ _ _ _ _ z t => exact z.trans t
  intro y
  exact (respected (h y)).mp ⟨a,.refl _⟩
