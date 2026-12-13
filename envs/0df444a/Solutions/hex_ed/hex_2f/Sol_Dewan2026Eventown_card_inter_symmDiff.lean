-- Prove2me | solution 1 for Dewan2026Eventown.card_inter_symmDiff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:02:03.684042+00:00
-- url     : https://prove2.me/submissions/9ea0c483-646c-4929-a747-8a8ef0195f53

import Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
import Mathlib
open Dewan2026Eventown

open Finset

theorem solution {n : ℕ} (A B C : Finset (Fin n)) :
    (C ∩ symmDiff A B).card + 2 * (C ∩ A ∩ B).card = (C ∩ A).card + (C ∩ B).card := by
  have h1 : C ∩ symmDiff A B = ((C ∩ A) \ (C ∩ A ∩ B)) ∪ ((C ∩ B) \ (C ∩ A ∩ B)) := by
    ext x; simp [Finset.mem_symmDiff]; tauto
  have hd : Disjoint ((C ∩ A) \ (C ∩ A ∩ B)) ((C ∩ B) \ (C ∩ A ∩ B)) := by
    rw [Finset.disjoint_left]; intro x; simp; tauto
  have e1 := Finset.card_sdiff_add_card_eq_card (s := C ∩ A ∩ B) (t := C ∩ A) (by intro x; simp; tauto)
  have e2 := Finset.card_sdiff_add_card_eq_card (s := C ∩ A ∩ B) (t := C ∩ B) (by intro x; simp; tauto)
  rw [h1, Finset.card_union_of_disjoint hd]
  omega


