-- Prove2me | solution 1 for PrimeGap186.kloosterman2_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T10:07:24.231338+00:00
-- url     : https://prove2.me/submissions/86ea02c8-6ff2-4951-b86d-d423049a5983

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open scoped BigOperators ComplexConjugate
namespace PrimeGap186
variable (p : ℕ) [Fact p.Prime]

private theorem row_orth (u v : (ZMod p)ˣ) :
    (∑ c : ZMod p, ZMod.stdAddChar ((u : ZMod p) + c / (u : ZMod p)) *
      conj (ZMod.stdAddChar ((v : ZMod p) + c / (v : ZMod p)))) =
    if u = v then (p : ℂ) else 0 := by
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  calc
    _ = ∑ c : ZMod p, ψ ((u : ZMod p) - v) *
          ψ (c * ((u : ZMod p)⁻¹ - (v : ZMod p)⁻¹)) := by
      apply Finset.sum_congr rfl
      intro c _
      dsimp [ψ]
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
      by_cases h : u = v
      · subst v
        simp only [sub_self, if_true, ZMod.card, AddChar.map_zero_eq_one, one_mul]
      · have hv : (u : ZMod p) ≠ v := fun e => h (Units.ext e)
        have hi : (u : ZMod p)⁻¹ - (v : ZMod p)⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_injective.ne hv)
        rw [if_neg hi, if_neg h, Nat.cast_zero, mul_zero]

end PrimeGap186
open PrimeGap186
theorem solution (p : ℕ) [Fact p.Prime] :
    ∑ c : ZMod p, ‖unnormalizedKloosterman2 p c‖ ^ 2 =
      (p : ℝ) * (p - 1 : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, unnormalizedKloosterman2,
    map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hp : 1 ≤ p := (Fact.out : Nat.Prime p).one_le
  calc
    _ = ∑ _u : (ZMod p)ˣ, (p : ℂ) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      simp_rw [row_orth]
      simp
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card_units, nsmul_eq_mul, Nat.cast_sub hp, Nat.cast_one, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one, mul_comm]

