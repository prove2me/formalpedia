-- Prove2me | solution 1 for ElliottHalberstam.primitiveEnergy_tail
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:28:00.391238+00:00
-- url     : https://prove2.me/submissions/fc72cb14-db1e-4a61-bd25-da22158c7ba5

import Mathlib
import Definitions.hex_d6.hex_79.Def_EH_CharacterDiagonal
import Theorems.hex_39.hex_20.Thm_ElliottHalberstam_primitiveEnergy_block

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

/-- Dyadic blocks `(2^j U, 2^(j+1) U]`, `j < J`, tile `(U, 2^J U]`. -/
theorem sum_dyadic {R : Type*} [AddCommMonoid R] (f : ℕ → R) (U J : ℕ) :
    ∑ j ∈ range J, ∑ d ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), f d =
      ∑ d ∈ Ioc U (2 ^ J * U), f d := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih, show 2 ^ (J + 1) * U = 2 * (2 ^ J * U) by ring]
    exact sum_Ioc_consecutive f (Nat.le_mul_of_pos_left U (by positivity)) (by omega)

end ElliottHalberstam
end

section
open Finset ArithmeticFunction
open scoped Classical

namespace ElliottHalberstam

theorem primitiveEnergy_nonneg (x : ℝ) (d : ℕ) : 0 ≤ primitiveEnergy x d :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

end ElliottHalberstam
end

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam
theorem solution {x : ℝ} (hx : 2 < x) {R : ℕ} (hR : 1 ≤ R) (Q : ℕ) :
    ∑ d ∈ Ioc R Q, (d.totient : ℝ)⁻¹ * primitiveEnergy x d ≤
      (Nat.log 2 Q + 1 : ℕ) * ((8 * x / R + 20 * Q) * (x * Real.log x ^ 2)) := by
  have hx0 : 0 < x := by linarith
  let J := Nat.log 2 Q + 1
  have hQJ : Q ≤ 2 ^ J * R :=
    (Nat.lt_pow_succ_log_self (by norm_num) Q).le.trans (Nat.le_mul_of_pos_right _ hR)
  let f := fun d : ℕ ↦ if d ≤ Q then (d.totient : ℝ)⁻¹ * primitiveEnergy x d else 0
  have hf0 (d) : 0 ≤ f d := by
    unfold f
    split
    · exact mul_nonneg (by positivity) (primitiveEnergy_nonneg _ _)
    · exact le_rfl
  have hfle (d) : f d ≤ (d.totient : ℝ)⁻¹ * primitiveEnergy x d := by
    unfold f
    split
    · exact le_rfl
    · exact mul_nonneg (by positivity) (primitiveEnergy_nonneg _ _)
  calc
    _ = ∑ d ∈ Ioc R Q, f d := sum_congr rfl fun d hd ↦ by simp [f, (mem_Ioc.mp hd).2]
    _ ≤ ∑ d ∈ Ioc R (2 ^ J * R), f d :=
      sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl hQJ) fun d _ _ ↦ hf0 d
    _ = ∑ j ∈ range J, ∑ d ∈ Ioc (2 ^ j * R) (2 * (2 ^ j * R)), f d := (sum_dyadic f R J).symm
    _ ≤ ∑ _j ∈ range J, (8 * x / R + 20 * Q) * (x * Real.log x ^ 2) := by
      refine sum_le_sum fun j _ ↦ ?_
      let M := 2 ^ j * R
      have hRM : R ≤ M := Nat.le_mul_of_pos_left R (by positivity)
      rcases le_or_gt Q M with h | h
      · refine le_of_eq_of_le (sum_eq_zero fun d hd ↦ ?_) (by positivity)
        have h' : M < d := (mem_Ioc.mp hd).1
        simp [f, show ¬ d ≤ Q by omega]
      · exact (sum_le_sum fun d _ ↦ hfle d).trans (primitiveEnergy_block hx hR hRM h.le)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
