-- Prove2me | solution 1 for N4Code.count_le_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:47:51.201732+00:00
-- url     : https://prove2.me/submissions/9f1aaed5-3b18-48f2-8529-6df52b6201bb

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_c8.hex_85.Thm_N4Code_flip_uniform
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} {C C' : Code n} (hC : IsLinear C) (hC' : IsLinear C')
    {ρ : Equiv (Fin 4) (Fin 4)} {p : Equiv (Fin n) (Fin n)} {f : Fin n → Bool}
    (hh : ∀ t : Fin n, C' (p t) = rowPermute ρ (if f t then flipCol (C t) else C t))
    {i : ℕ} (hi : i = 3 ∨ i = 5 ∨ i = 6) (ti : Fin n) (hti : colVal (C ti) = i) :
    count C i ≤ count C' (actType ρ (f ti) i) := by
  rw [count_eq_card C i, count_eq_card C' (actType ρ (f ti) i)]
  have hsub : (Finset.univ.filter fun t : Fin n => colVal (C t) = i).image p ⊆
      Finset.univ.filter fun u : Fin n => colVal (C' u) = actType ρ (f ti) i := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
    have hcv : colVal (C t) = i := (Finset.mem_filter.mp ht).2
    have hc : C t = col356 i := by
      rcases hi with h3 | h5 | h6
      · rw [h3]
        exact (colVal_eq_three_iff_col3 (C t)).mp (by simpa [h3] using hcv)
      · rw [h5]
        exact (colVal_eq_five_iff_col5 (C t)).mp (by simpa [h5] using hcv)
      · rw [h6]
        exact (colVal_eq_six_iff_col6 (C t)).mp (by simpa [h6] using hcv)
    have hf : f t = f ti := flip_uniform hC hC' hh hi hcv hti
    have heq : colVal (C' (p t)) = actType ρ (f ti) i := by
      rw [hh t]
      rw [actType, hf, hc]
    exact Finset.mem_filter.mpr ⟨by simp, heq⟩
  calc
    (Finset.univ.filter fun t : Fin n => colVal (C t) = i).card =
        ((Finset.univ.filter fun t : Fin n => colVal (C t) = i).image p).card := by
      exact (Finset.card_image_of_injective _ p.injective).symm
    _ ≤ (Finset.univ.filter fun u : Fin n => colVal (C' u) = actType ρ (f ti) i).card :=
      Finset.card_le_card hsub
end N4Code
