-- Prove2me | solution 1 for N4Code.n2_strict_better_of_not_distinct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:46.806874+00:00
-- url     : https://prove2.me/submissions/dec42de7-924e-4d0f-af2d-9459db4f11ad

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_3b.hex_e7.Thm_N4Code_F2_rows_all
import Theorems.hex_9b.hex_71.Thm_N4Code_word2_card
import Theorems.hex_7c.hex_6b.Thm_N4Code_universalStrictBetter_of_rows_subset


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {C : Code 2} (hnd : ¬ DistinctRows C) :
    UniversalStrictBetter F2 C := by
  have hnew : ∃ j' : Fin 4, ∀ j : Fin 4, row C j ≠ row F2 j' := by
    by_contra hnot
    have hall : ∀ j' : Fin 4, ∃ j : Fin 4, row C j = row F2 j' := by
      intro j'
      by_contra h
      exact hnot ⟨j', by intro j hj; exact h ⟨j, hj⟩⟩
    have himg : (Finset.univ : Finset (Word 2)) ⊆
        (Finset.univ.image (fun j : Fin 4 => row C j)) := by
      intro y hy
      rcases F2_rows_all y with ⟨j', hj'⟩
      rcases hall j' with ⟨j, hj⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by rw [hj, hj']⟩
    have hcard : (Finset.univ.image (fun j : Fin 4 => row C j)).card = 4 := by
      have hle : (Finset.univ.image (fun j : Fin 4 => row C j)).card ≤
          (Finset.univ : Finset (Word 2)).card :=
        Finset.card_le_card (by intro x hx; exact Finset.mem_univ x)
      have hge : (Finset.univ : Finset (Word 2)).card ≤
          (Finset.univ.image (fun j : Fin 4 => row C j)).card := Finset.card_le_card himg
      have hcw : (Finset.univ : Finset (Word 2)).card = 4 := word2_card
      omega
    have hdist' : DistinctRows C := by
      have hinj : Set.InjOn (fun j : Fin 4 => row C j) (Finset.univ : Finset (Fin 4)) := by
        apply (Finset.card_image_iff).mp
        rw [hcard]
        rw [Finset.card_univ]
        norm_num
      intro i j hij hrow
      exact hij (hinj (by simp) (by simp) hrow)
    exact hnd hdist'
  have hsup : ∀ j : Fin 4, ∃ j' : Fin 4, row C j = row F2 j' := by
    intro j
    rcases F2_rows_all (row C j) with ⟨j', hj'⟩
    exact ⟨j', hj'.symm⟩
  exact universalStrictBetter_of_rows_subset C F2 hsup hnew
end N4Code
