-- Prove2me | solution 1 for Nikodym.LowerBound.card_ge_pow_sub_of_interface
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:25:38.422202+00:00
-- url     : https://prove2.me/submissions/d71412df-6431-4791-ac93-a88d7086c38d

import Definitions.hex_71.hex_96.Def_Nikodym_Definition
import Definitions.hex_68.hex_fb.Def_Nikodym_LowerBound_CarrierBound
import Definitions.hex_98.hex_72.Def_Nikodym_LowerBound_Main
import Theorems.hex_65.hex_96.Thm_Nikodym_LowerBound_card_compl_pow_mul_card_le_of_interface
import Theorems.hex_06.hex_ff.Thm_Nikodym_LowerBound_LineIn_le


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {F : Type*} [Field F] [Fintype F] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (H : AlgebraInterface F d) (hd : 2 ≤ d)
    (N : Finset (Fin d → F)) (hN : IsNikodym N) :
    (Fintype.card F : ℝ) ^ d -
        (8 * d ^ 2 + 1) * (Fintype.card F : ℝ) ^ ((d : ℝ) - 2 ^ (1 - (d : ℝ))) ≤
      N.card := by
  classical
  have h := card_compl_pow_mul_card_le_of_interface H hd N hN
  set q := Fintype.card F with hq_def
  set m := 2 ^ (d - 1) with hm_def
  have hm : 0 < m := by positivity
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hq : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos
  have hNq : N.card ≤ q ^ d := by
    have h := card_le_univ N
    rwa [Fintype.card_fun, Fintype.card_fin] at h
  -- the real form of C10
  have hR : ((q ^ d - N.card : ℕ) : ℝ) ^ m * q ≤ (8 * d ^ 2 + 1) ^ m * (q : ℝ) ^ (d * m) := by
    exact_mod_cast h
  -- the exponent `2 ^ (1 - d)` is `1 / m`
  have hexp : (2 : ℝ) ^ (1 - (d : ℝ)) = (m : ℝ)⁻¹ := by
    have h1 : (1 : ℝ) - d = -((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]
      push_cast
      ring
    rw [h1, Real.rpow_neg (by norm_num), Real.rpow_natCast, hm_def]
    push_cast
    rfl
  -- take `m`-th roots
  have hX : ((q ^ d - N.card : ℕ) : ℝ) ≤
      (8 * d ^ 2 + 1) * (q : ℝ) ^ ((d : ℝ) - 2 ^ (1 - (d : ℝ))) := by
    rw [hexp]
    refine le_of_pow_le_pow_left₀ hm.ne' (by positivity) ?_
    have hpow : ((q : ℝ) ^ ((d : ℝ) - (m : ℝ)⁻¹)) ^ m = (q : ℝ) ^ (d * m) / q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, sub_mul, inv_mul_cancel₀ hm',
        Real.rpow_sub hq, Real.rpow_one, ← Nat.cast_mul, Real.rpow_natCast]
    rw [mul_pow, hpow, mul_div_assoc', le_div_iff₀ hq]
    exact hR
  rw [Nat.cast_sub hNq, Nat.cast_pow] at hX
  linarith
end Nikodym.LowerBound
