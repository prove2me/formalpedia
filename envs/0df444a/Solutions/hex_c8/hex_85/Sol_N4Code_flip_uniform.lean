-- Prove2me | solution 1 for N4Code.flip_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:46:53.978242+00:00
-- url     : https://prove2.me/submissions/bdecae4c-d5b0-4913-8cfc-2e8c729265c2

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_26.hex_da.Thm_N4Code_flip_unflip_contradiction
import Theorems.hex_00.hex_03.Thm_N4Code_image_type_in_356
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} {C C' : Code n} (hC : IsLinear C) (hC' : IsLinear C')
    {ρ : Equiv (Fin 4) (Fin 4)} {p : Equiv (Fin n) (Fin n)} {f : Fin n → Bool}
    (hh : ∀ t : Fin n, C' (p t) = rowPermute ρ (if f t then flipCol (C t) else C t))
    {i : ℕ} (hi : i = 3 ∨ i = 5 ∨ i = 6)
    {t₁ t₂ : Fin n} (ht1 : colVal (C t₁) = i) (ht2 : colVal (C t₂) = i) :
    f t₁ = f t₂ := by
  by_cases h1 : f t₁ = true
  · by_cases h2 : f t₂ = true
    · exact h1.trans h2.symm
    · exfalso
      have h2' : f t₂ = false := by
        by_cases hb : f t₂ = true
        · exfalso
          exact h2 hb
        · cases h : f t₂ <;> simp [h] at hb ⊢
      -- t₁ is flipped, t₂ is not; both images are linear types
      have himg1 : colVal (rowPermute ρ (flipCol (C t₁))) = 3 ∨
          colVal (rowPermute ρ (flipCol (C t₁))) = 5 ∨
          colVal (rowPermute ρ (flipCol (C t₁))) = 6 := by
        have h' : colVal (rowPermute ρ (if f t₁ then flipCol (C t₁) else C t₁)) = 3 ∨
            colVal (rowPermute ρ (if f t₁ then flipCol (C t₁) else C t₁)) = 5 ∨
            colVal (rowPermute ρ (if f t₁ then flipCol (C t₁) else C t₁)) = 6 :=
          image_type_in_356 hC hC' hh t₁ (by
            rcases hi with h3 | h5 | h6
            · exact Or.inl (by simpa [h3] using ht1)
            · exact Or.inr (Or.inl (by simpa [h5] using ht1))
            · exact Or.inr (Or.inr (by simpa [h6] using ht1)))
        simpa [h1] using h'
      have himg2 : colVal (rowPermute ρ (C t₂)) = 3 ∨
          colVal (rowPermute ρ (C t₂)) = 5 ∨
          colVal (rowPermute ρ (C t₂)) = 6 := by
        have h' : colVal (rowPermute ρ (if f t₂ then flipCol (C t₂) else C t₂)) = 3 ∨
            colVal (rowPermute ρ (if f t₂ then flipCol (C t₂) else C t₂)) = 5 ∨
            colVal (rowPermute ρ (if f t₂ then flipCol (C t₂) else C t₂)) = 6 :=
          image_type_in_356 hC hC' hh t₂ (by
            rcases hi with h3 | h5 | h6
            · exact Or.inl (by simpa [h3] using ht2)
            · exact Or.inr (Or.inl (by simpa [h5] using ht2))
            · exact Or.inr (Or.inr (by simpa [h6] using ht2)))
        simpa [h2'] using h'
      -- the two columns have the same type, hence are equal
      have hc : C t₁ = C t₂ := by
        rcases hi with h3 | h5 | h6
        · have h1' : C t₁ = col3 := (colVal_eq_three_iff_col3 (C t₁)).mp (by simpa [h3] using ht1)
          have h2' : C t₂ = col3 := (colVal_eq_three_iff_col3 (C t₂)).mp (by simpa [h3] using ht2)
          exact h1'.trans h2'.symm
        · have h1' : C t₁ = col5 := (colVal_eq_five_iff_col5 (C t₁)).mp (by simpa [h5] using ht1)
          have h2' : C t₂ = col5 := (colVal_eq_five_iff_col5 (C t₂)).mp (by simpa [h5] using ht2)
          exact h1'.trans h2'.symm
        · have h1' : C t₁ = col6 := (colVal_eq_six_iff_col6 (C t₁)).mp (by simpa [h6] using ht1)
          have h2' : C t₂ = col6 := (colVal_eq_six_iff_col6 (C t₂)).mp (by simpa [h6] using ht2)
          exact h1'.trans h2'.symm
      exact flip_unflip_contradiction (c := C t₂) (by simpa [hc] using himg2)
        (by simpa [hc] using himg1)
  · have h1' : f t₁ = false := by
      by_cases hb : f t₁ = true
      · exfalso
        exact h1 hb
      · cases h : f t₁ <;> simp [h] at hb ⊢
    by_cases h2 : f t₂ = true
    · exfalso
      -- t₂ flipped, t₁ not
      have himg1 : colVal (rowPermute ρ (C t₁)) = 3 ∨
          colVal (rowPermute ρ (C t₁)) = 5 ∨
          colVal (rowPermute ρ (C t₁)) = 6 := by
        have h' : colVal (rowPermute ρ (if f t₁ then flipCol (C t₁) else C t₁)) = 3 ∨
            colVal (rowPermute ρ (if f t₁ then flipCol (C t₁) else C t₁)) = 5 ∨
            colVal (rowPermute ρ (if f t₁ then flipCol (C t₁) else C t₁)) = 6 :=
          image_type_in_356 hC hC' hh t₁ (by
            rcases hi with h3 | h5 | h6
            · exact Or.inl (by simpa [h3] using ht1)
            · exact Or.inr (Or.inl (by simpa [h5] using ht1))
            · exact Or.inr (Or.inr (by simpa [h6] using ht1)))
        simpa [h1'] using h'
      have himg2 : colVal (rowPermute ρ (flipCol (C t₂))) = 3 ∨
          colVal (rowPermute ρ (flipCol (C t₂))) = 5 ∨
          colVal (rowPermute ρ (flipCol (C t₂))) = 6 := by
        have h' : colVal (rowPermute ρ (if f t₂ then flipCol (C t₂) else C t₂)) = 3 ∨
            colVal (rowPermute ρ (if f t₂ then flipCol (C t₂) else C t₂)) = 5 ∨
            colVal (rowPermute ρ (if f t₂ then flipCol (C t₂) else C t₂)) = 6 :=
          image_type_in_356 hC hC' hh t₂ (by
            rcases hi with h3 | h5 | h6
            · exact Or.inl (by simpa [h3] using ht2)
            · exact Or.inr (Or.inl (by simpa [h5] using ht2))
            · exact Or.inr (Or.inr (by simpa [h6] using ht2)))
        simpa [h2] using h'
      have hc : C t₁ = C t₂ := by
        rcases hi with h3 | h5 | h6
        · have h1' : C t₁ = col3 := (colVal_eq_three_iff_col3 (C t₁)).mp (by simpa [h3] using ht1)
          have h2' : C t₂ = col3 := (colVal_eq_three_iff_col3 (C t₂)).mp (by simpa [h3] using ht2)
          exact h1'.trans h2'.symm
        · have h1' : C t₁ = col5 := (colVal_eq_five_iff_col5 (C t₁)).mp (by simpa [h5] using ht1)
          have h2' : C t₂ = col5 := (colVal_eq_five_iff_col5 (C t₂)).mp (by simpa [h5] using ht2)
          exact h1'.trans h2'.symm
        · have h1' : C t₁ = col6 := (colVal_eq_six_iff_col6 (C t₁)).mp (by simpa [h6] using ht1)
          have h2' : C t₂ = col6 := (colVal_eq_six_iff_col6 (C t₂)).mp (by simpa [h6] using ht2)
          exact h1'.trans h2'.symm
      exact flip_unflip_contradiction (c := C t₁) (by simpa [hc] using himg1)
        (by simpa [hc] using himg2)
    · have h2' : f t₂ = false := by
        by_cases hb : f t₂ = true
        · exfalso
          exact h2 hb
        · cases h : f t₂ <;> simp [h] at hb ⊢
      exact h1'.trans h2'.symm
end N4Code
