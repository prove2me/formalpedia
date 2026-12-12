-- Prove2me | solution 1 for StabilizerExtentGeometry.signedSum_bound_of_odd_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:06:46.450487+00:00
-- url     : https://prove2.me/submissions/5b8292d4-c69d-449b-be6c-ab2be8ad3066

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A
import Theorems.hex_44.hex_f4.Thm_StabilizerExtentGeometry_sq_le_196

open StabilizerExtentGeometry

theorem solution :
    ∀ xs : List Bool, xs.length = 16 → xorList xs = true →
      signedSum xs * signedSum xs ≤ 196 := by
  have hgen : ∀ (l : List Bool) (accS : Int) (accX : Bool),
      ∃ t : Nat, t ≤ l.length ∧
        l.foldl (fun a b => a + if b then (-1 : Int) else 1) accS = accS + (l.length : Int) - 2 * (t : Int) ∧
        l.foldl xor accX = xor accX (t % 2 == 1) := by
    intro l
    induction l with
    | nil =>
      intro accS accX
      refine ⟨0, Nat.le_refl 0, by simp, by cases accX <;> rfl⟩
    | cons b bs ih =>
      intro accS accX
      rcases ih (accS + if b then (-1 : Int) else 1) (xor accX b) with ⟨t, hle, hsum, hxor⟩
      cases b
      · refine ⟨t, by simp; omega, ?_, ?_⟩
        · simp only [List.foldl]
          rw [hsum]
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        · simp only [List.foldl]
          rw [hxor]
          cases accX <;> rfl
      · refine ⟨t + 1, by simp; omega, ?_, ?_⟩
        · simp only [List.foldl, ↓reduceIte, List.length_cons]
          simp only [↓reduceIte] at hsum
          rw [hsum]
          omega
        · simp only [List.foldl]
          rw [hxor]
          have hmod : ((t + 1) % 2 == 1) = !(t % 2 == 1) := by
            have hcases : t % 2 = 0 ∨ t % 2 = 1 := by omega
            rcases hcases with h0 | h1
            · have : (t + 1) % 2 = 1 := by omega
              simp [h0, this]
            · have : (t + 1) % 2 = 0 := by omega
              simp [h1, this]
          rw [hmod]
          cases accX <;> cases (t % 2 == 1) <;> rfl
  intro xs hlen hpar
  rcases hgen xs 0 false with ⟨t, hle, hsum, hxor⟩
  unfold signedSum xorList at *
  rw [hsum]
  rw [hxor] at hpar
  rw [hlen] at hle
  have hodd : t % 2 = 1 := by
    have hcases : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases hcases with h0 | h1
    · simp [h0] at hpar
    · exact h1
  have hlo : -14 ≤ (0 : Int) + (xs.length : Int) - 2 * (t : Int) := by rw [hlen]; omega
  have hhi : (0 : Int) + (xs.length : Int) - 2 * (t : Int) ≤ 14 := by rw [hlen]; omega
  exact sq_le_196 _ hlo hhi
