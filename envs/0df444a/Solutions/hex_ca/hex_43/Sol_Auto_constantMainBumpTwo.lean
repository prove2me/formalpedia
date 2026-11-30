-- Prove2me | solution 1 for Auto.constantMainBumpTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:33:34.942631+00:00
-- url     : https://prove2.me/submissions/88296e3e-30e8-428c-bd10-8b95f453379b

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_e7.hex_70.Thm_Auto_aux_mainBumpTwo_C_absDerivFourierTPhiThreeLe_two_pos
public import Theorems.hex_33.hex_5d.Thm_Auto_aux_mainBumpTwo_C_mainAuxTwo_sharp
public import Theorems.hex_a1.hex_32.Thm_Auto_aux_mainBumpTwo_C_absDerivFourierTPhiThreeLe_two_sharp

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    C_mainBumpTwo n < (27 / 32 : ℝ) * (2 : ℝ) ^ 658 := by
  let c : ℝ := C_absDerivFourierTPhiThreeLe 2
  let d : ℝ := (41 / 64 : ℝ) * (2 : ℝ) ^ 41
  have hc : 0 < c := aux_mainBumpTwo_C_absDerivFourierTPhiThreeLe_two_pos
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hcd : c < d := by
    simpa [c, d] using aux_mainBumpTwo_C_absDerivFourierTPhiThreeLe_two_sharp
  have hsq : c ^ 2 < d ^ 2 :=
    (sq_lt_sq₀ hc.le hd.le).2 hcd
  have haux := aux_mainBumpTwo_C_mainAuxTwo_sharp hn
  unfold C_mainBumpTwo
  calc
    C_mainAuxTwo n * C_absDerivFourierTPhiThreeLe 2 ^ 2 <
        ((4191 / 8192 : ℝ) * (2 : ℝ) ^ 578) *
          C_absDerivFourierTPhiThreeLe 2 ^ 2 := by
      exact mul_lt_mul_of_pos_right haux (sq_pos_of_pos hc)
    _ < ((4191 / 8192 : ℝ) * (2 : ℝ) ^ 578) * d ^ 2 := by
      exact mul_lt_mul_of_pos_left (by simpa [c] using hsq) (by positivity)
    _ = ((4191 / 8192 : ℝ) * (41 / 64 : ℝ) ^ 2) * (2 : ℝ) ^ 660 := by
      dsimp [d]
      rw [mul_pow, ← pow_mul]
      calc
        (4191 / 8192 : ℝ) * (2 : ℝ) ^ 578 *
            ((41 / 64 : ℝ) ^ 2 * (2 : ℝ) ^ (41 * 2)) =
            ((4191 / 8192 : ℝ) * (41 / 64 : ℝ) ^ 2) *
              ((2 : ℝ) ^ 578 * (2 : ℝ) ^ (41 * 2)) := by
                set_option exponentiation.threshold 1000 in
                  ring
        _ = ((4191 / 8192 : ℝ) * (41 / 64 : ℝ) ^ 2) * (2 : ℝ) ^ 660 := by
          rw [← pow_add]
    _ < (27 / 128 : ℝ) * (2 : ℝ) ^ 660 := by
      apply mul_lt_mul_of_pos_right
      · norm_num
      · positivity
    _ = (27 / 32 : ℝ) * (2 : ℝ) ^ 658 := by
      rw [show (660 : ℕ) = 2 + 658 by norm_num, pow_add]
      norm_num
      set_option exponentiation.threshold 1000 in
        ring
end Auto
