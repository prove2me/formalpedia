-- Prove2me | solution 1 for N4Code.weight04Count_replaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:07.878153+00:00
-- url     : https://prove2.me/submissions/3b376144-cf67-4e3c-8527-043f8783a9eb

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (ht : C t = col0) :
    weight04Count (replaceColumn C t col3) = weight04Count C - 1 := by
  unfold weight04Count
  have hw0 : colWeight col0 = 0 := by decide
  have hmem : t ∈ (Finset.univ.filter fun u : Fin n => colWeight (C u) = 0 ∨ colWeight (C u) = 4) := by
    exact Finset.mem_filter.mpr ⟨by simp, Or.inl (by rw [ht]; exact hw0)⟩
  have hfilter : (Finset.univ.filter fun u : Fin n =>
      colWeight (replaceColumn C t col3 u) = 0 ∨ colWeight (replaceColumn C t col3 u) = 4)
      = (Finset.univ.filter fun u : Fin n => colWeight (C u) = 0 ∨ colWeight (C u) = 4).erase t := by
    ext u
    constructor
    · intro hu
      by_cases hut : u = t
      · subst u
        have hc : replaceColumn C t col3 t = col3 := by simp [replaceColumn]
        have hu' := (Finset.mem_filter.mp hu).2
        rw [hc] at hu'
        have hw3 : colWeight col3 = 2 := by decide
        rcases hu' with h0' | h4' <;> omega
      · have hsame : replaceColumn C t col3 u = C u := by simp [replaceColumn, hut]
        exact Finset.mem_erase.mpr ⟨hut, Finset.mem_filter.mpr ⟨by simp, by simpa [hsame] using hu⟩⟩
    · intro hu
      rcases Finset.mem_erase.mp hu with ⟨hut, hu0⟩
      have hsame : replaceColumn C t col3 u = C u := by simp [replaceColumn, hut]
      exact Finset.mem_filter.mpr ⟨by simp, by simpa [hsame] using (Finset.mem_filter.mp hu0).2⟩
  rw [hfilter, Finset.card_erase_of_mem hmem]
end N4Code
