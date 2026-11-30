-- Prove2me | Theorems.hex_3b.hex_ca.Thm_Auto_aux_kernelSequenceSeminorm_tensorSquareExtension_last_mono
-- name    : Auto.aux_kernelSequenceSeminorm_tensorSquareExtension_last_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:03:17.384767+00:00
-- url     : https://prove2.me/theorems/3bca8a89-ffbd-4d7c-accf-81ccb7a834c6
-- title:
--   Auto: aux kernel Sequence Seminorm tensor Square Extension last mono
-- statement:
--   The kernel-sequence seminorm preserves the preceding terminal-extension order.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L402-L496
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L402-L496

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

theorem Auto.aux_kernelSequenceSeminorm_tensorSquareExtension_last_mono
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (M N : ℤ → MKernel k)
    (hM : ∀ j, MemW0 (M j)) (hN : ∀ j, MemW0 (N j))
    (hM_nonneg : ∀ j y, 0 ≤ M j y) (hMN : ∀ j y, M j y ≤ N j y)
    (phi : ℤ → ℝ → ℝ) (hphi : ∀ j, MemW0 (phi j)) :
    kernelSequenceSeminorm n (k + 1) (by omega) (by omega)
      (fun j => tensorSquareExtension (k + 1) (by omega) (Fin.last k) (M j) (phi j)) ≤
    kernelSequenceSeminorm n (k + 1) (by omega) (by omega)
      (fun j => tensorSquareExtension (k + 1) (by omega) (Fin.last k) (N j) (phi j)) := by sorry
