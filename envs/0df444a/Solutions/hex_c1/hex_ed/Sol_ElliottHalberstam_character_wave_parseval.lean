-- Prove2me | solution 1 for ElliottHalberstam.character_wave_parseval
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:25:23.750876+00:00
-- url     : https://prove2.me/submissions/9cb21ad9-40a5-41a2-931b-d535aa639b58

import Mathlib
import Definitions.hex_02.hex_3e.Def_EH_ResidueMeanSquare

section
open Finset
open scoped Classical

namespace ElliottHalberstam

theorem unit_character_inner {q : ℕ} [NeZero q] (χ ξ : DirichletCharacter ℂ q) :
    ∑ a : (ZMod q)ˣ, (starRingEnd ℂ) (χ a) * ξ a =
      if χ = ξ then (q.totient : ℂ) else 0 := by
  have he (a : (ZMod q)ˣ) :
      (starRingEnd ℂ) (χ a) * ξ a = (χ⁻¹ * ξ) (a : ZMod q) := by
    rw [MulChar.mul_apply, MulChar.inv_apply_eq_inv', Complex.inv_eq_conj (χ.unit_norm_eq_one a)]
  simp_rw [he]
  by_cases h : χ = ξ
  · subst ξ
    simp [MulChar.one_apply_coe, ZMod.card_units_eq_totient]
  · rw [if_neg h]
    have hn : χ⁻¹ * ξ ≠ 1 := fun e ↦ h (eq_of_inv_mul_eq_one e)
    rw [← MulChar.sum_eq_zero_of_ne_one hn]
    refine Fintype.sum_of_injective (fun a : (ZMod q)ˣ ↦ (a : ZMod q)) Units.val_injective _ _
      (fun a ha ↦ ?_) fun _ ↦ rfl
    exact MulChar.map_nonunit _ fun hu ↦ ha ⟨hu.unit, rfl⟩

end ElliottHalberstam
end

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {q : ℕ} [NeZero q] (S : Finset (DirichletCharacter ℂ q))
    (c : DirichletCharacter ℂ q → ℂ) :
    ∑ a : (ZMod q)ˣ, ‖∑ χ ∈ S, (starRingEnd ℂ) (χ a) * c χ‖ ^ 2 =
      q.totient * ∑ χ ∈ S, ‖c χ‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hi (z : ℂ) : (starRingEnd ℂ) ((starRingEnd ℂ) z) = z := by simp
  simp_rw [← Complex.mul_conj', map_sum, map_mul, hi, sum_mul_sum]
  calc
    _ = ∑ χ ∈ S, ∑ ξ ∈ S, c χ * (starRingEnd ℂ) (c ξ) *
        ∑ a : (ZMod q)ˣ, (starRingEnd ℂ) (χ a) * ξ a := by
      rw [sum_comm]
      refine sum_congr rfl fun χ _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun ξ _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun a _ ↦ by ring
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun χ hχ ↦ ?_
      simp_rw [unit_character_inner]
      rw [sum_eq_single_of_mem χ hχ (fun ξ _ hne ↦ by simp [Ne.symm hne])]
      simp [mul_comm]
