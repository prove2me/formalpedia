-- Prove2me | solution 1 for Auto.aux_leftBumpOne_constant_sharp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:52:55.177135+00:00
-- url     : https://prove2.me/submissions/4c3ed3eb-4531-4e7e-a448-887971b5d180

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_f6.hex_af.Thm_Auto_constantLeftBumpOneShortOne
public import Theorems.hex_9a.hex_be.Thm_Auto_constantLeftBumpOneLong
public import Theorems.hex_94.hex_99.Thm_Auto_aux_leftBumpOne_short_one_nonneg
public import Theorems.hex_ba.hex_2c.Thm_Auto_aux_leftBumpOne_short_two_nonneg
public import Theorems.hex_10.hex_bf.Thm_Auto_aux_leftBumpOne_short_two_sharp

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    C_leftBumpOne n < (23 / 32 : ℝ) * (2 : ℝ) ^ 636 := by
  let q : ℝ := 185801 / 262144
  have h1 : C_leftBumpOneShortOne n < q * (2 : ℝ) ^ 628 := by
    simpa [q] using constantLeftBumpOneShortOne hn
  have h2 : C_leftBumpOneShortTwo n < q * (2 : ℝ) ^ 630 := by
    simpa [q] using aux_leftBumpOne_short_two_sharp hn
  have hL : C_leftBumpOneLong n < (2 : ℝ) ^ 625 :=
    constantLeftBumpOneLong hn
  have h1nonneg := aux_leftBumpOne_short_one_nonneg n
  have h2nonneg := aux_leftBumpOne_short_two_nonneg n
  have hproduct : C_leftBumpOneShortOne n * C_leftBumpOneShortTwo n <
      (q * (2 : ℝ) ^ 629) ^ 2 := by
    calc
      C_leftBumpOneShortOne n * C_leftBumpOneShortTwo n <
          (q * (2 : ℝ) ^ 628) * (q * (2 : ℝ) ^ 630) :=
        mul_lt_mul_of_nonneg h1 h2 h1nonneg h2nonneg
      _ = q ^ 2 * ((2 : ℝ) ^ 628 * (2 : ℝ) ^ 630) := by
        set_option exponentiation.threshold 1000 in
          ring
      _ = q ^ 2 * ((2 : ℝ) ^ 629) ^ 2 := by
        congr 1
        rw [← pow_add, ← pow_mul]
      _ = (q * (2 : ℝ) ^ 629) ^ 2 := by rw [mul_pow]
  have hroot : Real.sqrt (C_leftBumpOneShortOne n) *
      Real.sqrt (C_leftBumpOneShortTwo n) < q * (2 : ℝ) ^ 629 := by
    apply (sq_lt_sq₀
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt h1nonneg, Real.sq_sqrt h2nonneg]
    exact hproduct
  have hshort : (2 : ℝ) ^ 7 * Real.sqrt (C_leftBumpOneShortOne n) *
      Real.sqrt (C_leftBumpOneShortTwo n) < q * (2 : ℝ) ^ 636 := by
    calc
      (2 : ℝ) ^ 7 * Real.sqrt (C_leftBumpOneShortOne n) *
          Real.sqrt (C_leftBumpOneShortTwo n) =
          (2 : ℝ) ^ 7 *
            (Real.sqrt (C_leftBumpOneShortOne n) *
              Real.sqrt (C_leftBumpOneShortTwo n)) := by ring
      _ < (2 : ℝ) ^ 7 * (q * (2 : ℝ) ^ 629) :=
        mul_lt_mul_of_pos_left hroot (by positivity)
      _ = q * (2 : ℝ) ^ 636 := by
        calc
          (2 : ℝ) ^ 7 * (q * (2 : ℝ) ^ 629) =
              q * ((2 : ℝ) ^ 7 * (2 : ℝ) ^ 629) := by
                set_option exponentiation.threshold 1000 in
                  ring
          _ = q * (2 : ℝ) ^ 636 := by rw [← pow_add]
  have hlong : 2 * C_leftBumpOneLong n <
      (1 / 1024 : ℝ) * (2 : ℝ) ^ 636 := by
    calc
      2 * C_leftBumpOneLong n < 2 * (2 : ℝ) ^ 625 :=
        mul_lt_mul_of_pos_left hL (by norm_num)
      _ = (1 / 1024 : ℝ) * (2 : ℝ) ^ 636 := by
        rw [show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num]
        field_simp
  unfold C_leftBumpOne
  calc
    (2 : ℝ) ^ 7 * Real.sqrt (C_leftBumpOneShortOne n) *
          Real.sqrt (C_leftBumpOneShortTwo n) + 2 * C_leftBumpOneLong n <
        q * (2 : ℝ) ^ 636 + (1 / 1024 : ℝ) * (2 : ℝ) ^ 636 :=
      add_lt_add hshort hlong
    _ = (q + 1 / 1024 : ℝ) * (2 : ℝ) ^ 636 := by
      set_option exponentiation.threshold 1000 in
        ring
    _ < (23 / 32 : ℝ) * (2 : ℝ) ^ 636 := by
      apply mul_lt_mul_of_pos_right
      · dsimp [q]
        norm_num
      · positivity
end Auto
