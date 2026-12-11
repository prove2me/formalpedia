-- Prove2me | solution 1 for Airr_80HVKY.PermanentCat0Cartier.CommRing.neg_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:55:04.334858+00:00
-- url     : https://prove2.me/submissions/ab91ec65-da72-4e29-a095-001a2aef574c

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution {R : Type} (K : CommRing R) (a b : R) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  have addz : ∀ x : R, K.add x K.zero = x := fun x => by rw [K.add_comm]; exact K.zero_add x
  have negl : ∀ x : R, K.add (K.neg x) x = K.zero := fun x => by rw [K.add_comm]; exact K.add_neg x
  have cancel : ∀ x : R, K.add x x = x → x = K.zero := fun x h => by
    have := congrArg (fun y => K.add y (K.neg x)) h
    simp only [K.add_assoc, K.add_neg, addz] at this
    exact this
  have h : K.add (K.add a b) (K.add (K.neg a) (K.neg b)) = K.zero := by
    calc _ = K.add (K.add b a) (K.add (K.neg a) (K.neg b)) := by rw [K.add_comm a b]
      _ = K.add b (K.add a (K.add (K.neg a) (K.neg b))) := K.add_assoc _ _ _
      _ = K.add b (K.add (K.add a (K.neg a)) (K.neg b)) := by rw [K.add_assoc a (K.neg a)]
      _ = K.add b (K.neg b) := by rw [K.add_neg, K.zero_add]
      _ = K.zero := K.add_neg b
  calc K.neg (K.add a b) = K.add (K.neg (K.add a b)) (K.add (K.add a b) (K.add (K.neg a) (K.neg b))) := by rw [h, addz]
    _ = K.add (K.add (K.neg (K.add a b)) (K.add a b)) (K.add (K.neg a) (K.neg b)) := (K.add_assoc _ _ _).symm
    _ = _ := by rw [negl, K.zero_add]
