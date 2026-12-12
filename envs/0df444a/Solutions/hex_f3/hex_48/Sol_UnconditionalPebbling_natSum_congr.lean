-- Prove2me | solution 1 for UnconditionalPebbling.natSum_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:57:22.702397+00:00
-- url     : https://prove2.me/submissions/7f684167-a840-4953-bd69-5c77b36a556a

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem solution {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    natSum n f = natSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
