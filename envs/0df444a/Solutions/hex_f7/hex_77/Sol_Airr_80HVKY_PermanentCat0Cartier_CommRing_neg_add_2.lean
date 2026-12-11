-- Prove2me | solution 2 for Airr_80HVKY.PermanentCat0Cartier.CommRing.neg_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:27:57.505127+00:00
-- url     : https://prove2.me/submissions/fc4bdbfd-c53b-494a-bdc6-00a90bc301a1

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY
import Theorems.hex_54.hex_49.Thm_Airr_80HVKY_PermanentCat0Cartier_CommRing_add_zero

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution {R : Type} (K : CommRing R) (a b : R) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  have h : K.add (K.add a b) (K.add (K.neg a) (K.neg b)) = K.zero := by
    rw [K.add_assoc a b _, ← K.add_assoc b (K.neg a) _, K.add_comm b (K.neg a),
        K.add_assoc (K.neg a) b _, K.add_neg, K.add_zero, K.add_neg]
  have h2 := congrArg (fun z => K.add (K.neg (K.add a b)) z) h
  rw [← K.add_assoc, K.add_comm (K.neg (K.add a b)) (K.add a b), K.add_neg, K.zero_add, K.add_zero] at h2
  exact h2.symm
