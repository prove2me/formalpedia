-- Prove2me | Theorems.hex_22.hex_69.Thm_Auto_aux_whitney_residue_kernel_sum
-- name    : Auto.aux_whitney_residue_kernel_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:01:14.308377+00:00
-- url     : https://prove2.me/theorems/22693772-e14f-5cb2-a70d-e575ec9c2b38
-- title:
--   Auto: aux whitney residue kernel sum
-- statement:
--   The Auto construction uses the aux whitney residue kernel sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5633-L5645
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5633-L5645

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

theorem Auto.aux_whitney_residue_kernel_sum (M : KernelSequence 1) (J : ℕ) :
    (fun y => ∑ j ∈ Finset.range J, M (j : ℤ) y) =
      fun y => ∑ s : Fin 11, ∑ q ∈ Finset.range ((J + 10 - s.1) / 11),
        M (11 * (q : ℤ) + (s.1 : ℤ)) y := by sorry
