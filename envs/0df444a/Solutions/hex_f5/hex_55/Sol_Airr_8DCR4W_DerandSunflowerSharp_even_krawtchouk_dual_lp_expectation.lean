-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.even_krawtchouk_dual_lp_expectation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:05:51.747365+00:00
-- url     : https://prove2.me/submissions/f81fc65e-b632-43ef-aa84-c560a084e603

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_71.hex_49.Thm_Airr_8DCR4W_DerandSunflowerSharp_eKraw_muSum_orthogonality
import Theorems.hex_c8.hex_54.Thm_Airr_8DCR4W_DerandSunflowerSharp_krawPoly_eKraw_ortho_gt
import Theorems.hex_87.hex_ed.Thm_Airr_8DCR4W_DerandSunflowerSharp_muSum_add
import Theorems.hex_6f.hex_21.Thm_Airr_8DCR4W_DerandSunflowerSharp_muSum_congr
import Theorems.hex_7d.hex_12.Thm_Airr_8DCR4W_DerandSunflowerSharp_muSum_mul_const

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (a b m : Nat) :
    ∀ k : Nat,
      muSum (a : Int) (b : Int) m (fun xs => krawPoly (a : Int) (b : Int) k xs * krawPoly (a : Int) (b : Int) k xs) =
      ((a + b : Nat) : Int) ^ m * (b : Int) ^ k * (biasedSum a b m k : Int) := by
  intro k
  induction k with
  | zero =>
    unfold krawPoly biasedSum
    rw [eKraw_muSum_orthogonality]
    simp only [↓reduceIte, Int.pow_zero, Int.mul_one, Int.natCast_add]
  | succ j ih =>
    change muSum (a : Int) (b : Int) m (fun xs =>
        ((b : Int) * krawPoly (a : Int) (b : Int) j xs + eKraw (a : Int) (b : Int) (j + 1) xs) *
        ((b : Int) * krawPoly (a : Int) (b : Int) j xs + eKraw (a : Int) (b : Int) (j + 1) xs)) = _
    have hexp : ∀ xs,
        ((b : Int) * krawPoly (a : Int) (b : Int) j xs + eKraw (a : Int) (b : Int) (j + 1) xs) *
        ((b : Int) * krawPoly (a : Int) (b : Int) j xs + eKraw (a : Int) (b : Int) (j + 1) xs) =
        (((b : Int) * (b : Int)) * (krawPoly (a : Int) (b : Int) j xs * krawPoly (a : Int) (b : Int) j xs) +
         (2 * (b : Int)) * (krawPoly (a : Int) (b : Int) j xs * eKraw (a : Int) (b : Int) (j + 1) xs)) +
        eKraw (a : Int) (b : Int) (j + 1) xs * eKraw (a : Int) (b : Int) (j + 1) xs := by
      intro xs
      let P := krawPoly (a : Int) (b : Int) j xs
      let E := eKraw (a : Int) (b : Int) (j + 1) xs
      change ((b : Int) * P + E) * ((b : Int) * P + E) =
        ((b : Int) * (b : Int) * (P * P) + 2 * (b : Int) * (P * E)) + E * E
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have c1 : (b : Int) * P * ((b : Int) * P) = (b : Int) * (b : Int) * (P * P) := by
        rw [Int.mul_assoc (b : Int) P, Int.mul_left_comm P (b : Int) P, ← Int.mul_assoc (b : Int) (b : Int)]
      have c2 : (b : Int) * P * E + E * ((b : Int) * P) = 2 * (b : Int) * (P * E) := by
        have h1 : E * ((b : Int) * P) = (b : Int) * (P * E) := by
          rw [Int.mul_comm E, Int.mul_assoc (b : Int) P E]
        have h2 : (b : Int) * P * E = (b : Int) * (P * E) := Int.mul_assoc _ _ _
        rw [h1, h2]
        have h2b : (2 : Int) * (b : Int) * (P * E) = (b : Int) * (P * E) + (b : Int) * (P * E) := by
          rw [Int.mul_assoc 2, Int.two_mul]
        exact h2b.symm
      rw [c1]
      omega
    rw [muSum_congr _ _ m _ _ hexp, muSum_add, muSum_add, muSum_mul_const, muSum_mul_const,
        ih, krawPoly_eKraw_ortho_gt _ _ m j (j + 1) (by omega), eKraw_muSum_orthogonality]
    simp only [↓reduceIte, Int.mul_zero, Int.add_zero]
    change (b : Int) * (b : Int) * (((a + b : Nat) : Int) ^ m * (b : Int) ^ j * (biasedSum a b m j : Int)) +
        ((a : Int) + (b : Int)) ^ m * (binom m (j + 1) : Int) * ((a : Int) * (b : Int)) ^ (j + 1) =
      ((a + b : Nat) : Int) ^ m * (b : Int) ^ (j + 1) * ((b * biasedSum a b m j + binom m (j + 1) * a ^ (j + 1) : Nat) : Int)
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    have t1 : (b : Int) * (b : Int) * (((a : Int) + (b : Int)) ^ m * (b : Int) ^ j * (biasedSum a b m j : Int)) =
        ((a : Int) + (b : Int)) ^ m * (b : Int) ^ (j + 1) * ((b : Int) * (biasedSum a b m j : Int)) := by
      let P := ((a : Int) + (b : Int)) ^ m
      let B := (b : Int)
      let Bj := (b : Int) ^ j
      let S := (biasedSum a b m j : Int)
      have hb : B ^ (j + 1) = B * Bj := Int.pow_succ' B j
      change B * B * (P * Bj * S) = P * B ^ (j + 1) * (B * S)
      rw [hb]
      have h1 : B * B * (P * Bj * S) = B * (B * (P * (Bj * S))) := by
        rw [Int.mul_assoc B B, Int.mul_assoc P Bj S]
      have h2 : B * (P * (Bj * S)) = P * (B * (Bj * S)) := Int.mul_left_comm B P _
      have h3 : B * (P * (B * (Bj * S))) = P * (B * (B * (Bj * S))) := Int.mul_left_comm B P _
      have h4 : B * (B * (Bj * S)) = (B * Bj) * (B * S) := by
        rw [Int.mul_left_comm B Bj S, ← Int.mul_assoc B Bj (B * S)]
      rw [h1, h2, h3, h4, ← Int.mul_assoc P (B * Bj) (B * S)]
    have t2 : ((a : Int) + (b : Int)) ^ m * (binom m (j + 1) : Int) * ((a : Int) * (b : Int)) ^ (j + 1) =
        ((a : Int) + (b : Int)) ^ m * (b : Int) ^ (j + 1) * ((binom m (j + 1) : Int) * (a : Int) ^ (j + 1)) := by
      rw [Int.mul_pow,
          Int.mul_assoc (((a : Int) + (b : Int)) ^ m) (binom m (j + 1) : Int),
          Int.mul_comm ((a : Int) ^ (j + 1)) ((b : Int) ^ (j + 1)),
          ← Int.mul_assoc (binom m (j + 1) : Int) ((b : Int) ^ (j + 1)),
          Int.mul_comm (binom m (j + 1) : Int) ((b : Int) ^ (j + 1)),
          Int.mul_assoc ((b : Int) ^ (j + 1)) (binom m (j + 1) : Int),
          ← Int.mul_assoc (((a : Int) + (b : Int)) ^ m) ((b : Int) ^ (j + 1))]
    rw [t1, t2, ← Int.mul_add]
