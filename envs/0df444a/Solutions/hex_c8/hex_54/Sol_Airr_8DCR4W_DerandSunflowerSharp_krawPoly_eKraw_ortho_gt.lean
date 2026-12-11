-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.krawPoly_eKraw_ortho_gt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:05:35.311836+00:00
-- url     : https://prove2.me/submissions/974a2a8d-0885-4fa6-a1f2-11a10391d2a5

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_71.hex_49.Thm_Airr_8DCR4W_DerandSunflowerSharp_eKraw_muSum_orthogonality
import Theorems.hex_87.hex_ed.Thm_Airr_8DCR4W_DerandSunflowerSharp_muSum_add
import Theorems.hex_6f.hex_21.Thm_Airr_8DCR4W_DerandSunflowerSharp_muSum_congr
import Theorems.hex_7d.hex_12.Thm_Airr_8DCR4W_DerandSunflowerSharp_muSum_mul_const

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (a b : Int) (m : Nat) :
    ∀ (k j : Nat), k < j →
      muSum a b m (fun xs => krawPoly a b k xs * eKraw a b j xs) = 0 := by
  intro k
  induction k with
  | zero =>
    intro j hkj
    unfold krawPoly
    rw [eKraw_muSum_orthogonality]
    have hne : 0 ≠ j := by omega
    simp only [hne, ↓reduceIte]
  | succ r ih =>
    intro j hkj
    unfold krawPoly
    have hsplit : ∀ xs, (b * krawPoly a b r xs + eKraw a b (r + 1) xs) * eKraw a b j xs =
        b * (krawPoly a b r xs * eKraw a b j xs) + eKraw a b (r + 1) xs * eKraw a b j xs := by
      intro xs; rw [Int.add_mul, Int.mul_assoc]
    rw [muSum_congr a b m _ _ hsplit, muSum_add, muSum_mul_const,
        ih j (by omega), eKraw_muSum_orthogonality]
    have hne : r + 1 ≠ j := by omega
    simp only [hne, ↓reduceIte, Int.mul_zero, Int.add_zero]
