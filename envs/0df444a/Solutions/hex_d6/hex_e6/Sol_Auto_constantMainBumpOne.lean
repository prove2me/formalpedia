-- Prove2me | solution 1 for Auto.constantMainBumpOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:30:08.110639+00:00
-- url     : https://prove2.me/submissions/af77ca72-7d45-407c-8f8b-94f1b37af313

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_45.hex_6b.Thm_Auto_aux_constantMainAuxOne_sharp
public import Theorems.hex_bc.hex_91.Thm_Auto_constantMainBumpOneLong

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    C_mainBumpOne n < (7 / 8 : ℝ) * (2 : ℝ) ^ 610 := by
  unfold C_mainBumpOne
  calc
    (2 : ℝ) ^ 4 * (3 * C_uniPair) ^ 2 * C_mainAuxOne n +
        2 * C_mainBumpOneLong n <
        (2 : ℝ) ^ 4 * (3 * C_uniPair) ^ 2 *
          ((1397 / 2048 : ℝ) * (2 : ℝ) ^ 573) +
          2 * ((11 / 16 : ℝ) * (2 : ℝ) ^ 606) := by
          exact add_lt_add
            (mul_lt_mul_of_pos_left (aux_constantMainAuxOne_sharp hn)
              (by norm_num [C_uniPair]))
            (mul_lt_mul_of_pos_left (constantMainBumpOneLong hn) (by norm_num))
    _ < (7 / 8 : ℝ) * (2 : ℝ) ^ 610 := by
      set_option exponentiation.threshold 1000 in
        norm_num [C_uniPair]
end Auto
