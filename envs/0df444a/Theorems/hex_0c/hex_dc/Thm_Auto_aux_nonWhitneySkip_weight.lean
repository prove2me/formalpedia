-- Prove2me | Theorems.hex_0c.hex_dc.Thm_Auto_aux_nonWhitneySkip_weight
-- name    : Auto.aux_nonWhitneySkip_weight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:36.556441+00:00
-- url     : https://prove2.me/theorems/0cdcccc2-7a69-44fb-a04d-cc752551926b
-- title:
--   Auto: aux non Whitney Skip weight
-- statement:
--   The odd-subsequence normalization produces the stated dyadic factor.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3377-L3434
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3377-L3434

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_nonWhitneySkip_weight {n J : ℕ} (hn : 2 ≤ n) (hJ : 0 < J) :
    min 1 (Real.rpow (J : ℝ)
      (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) =
      Real.rpow 2 (1 - Real.rpow 2 (2 - (n : ℝ))) *
        min 1 (Real.rpow ((2 * J : ℕ) : ℝ)
          (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) := by sorry
