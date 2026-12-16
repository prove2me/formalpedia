-- Prove2me | solution 1 for Kahana2026.rv_antitone
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:23:06.12967+00:00
-- url     : https://prove2.me/submissions/c9f18661-1578-4f3a-baff-8469ee1ea3c6

import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
import Mathlib
namespace Kahana2026

open Finset

theorem _root_.solution {I : Type} [Fintype I] {m : ℕ} {A : Fin m → Type} [∀ t, Fintype (A t)]
    [∀ t, Nonempty (A t)] (u : I → (t : Fin m) → A t → ℝ) (hu : ∀ i t a, 0 ≤ u i t a)
    (i : I) : Antitone (rv u i) := by
  intro a b hab
  unfold rv
  have hmono := Tuple.monotone_sort (fun t => - peak u i t)
  have hpk : ∀ t, 0 ≤ peak u i t := fun t => by
    unfold peak
    exact le_trans (hu i t (Classical.arbitrary _)) (Finset.le_sup' (u i t) (Finset.mem_univ _))
  by_cases hb : b < m
  · have ha : a < m := lt_of_le_of_lt hab hb
    rw [dif_pos ha, dif_pos hb]
    have := hmono (show (⟨a, ha⟩ : Fin m) ≤ ⟨b, hb⟩ from hab)
    simp only [Function.comp, neg_le_neg_iff] at this
    exact this
  · rw [dif_neg hb]
    split_ifs
    · exact hpk _
    · exact le_rfl

end Kahana2026

