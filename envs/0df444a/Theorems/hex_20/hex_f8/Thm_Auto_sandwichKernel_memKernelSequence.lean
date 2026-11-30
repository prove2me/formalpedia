-- Prove2me | Theorems.hex_20.hex_f8.Thm_Auto_sandwichKernel_memKernelSequence
-- name    : Auto.sandwichKernel_memKernelSequence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:04:30.054121+00:00
-- url     : https://prove2.me/theorems/20f8a49e-28c6-5070-b96f-9034a84350a3
-- title:
--   Auto: sandwich Kernel mem Kernel Sequence
-- statement:
--   A sandwich built from coordinatewise Wiener factors is a kernel sequence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1003-L1031
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L1003-L1031

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.sandwichKernel_memKernelSequence {n : ℕ} (γ : GeometricParameters n)
    (X : DoubleSequence γ.k) (hX : MemDoubleSequence γ.k X) (i : Fin γ.k) :
    MemKernelSequence γ.k (sandwichKernel γ X i) := by sorry
