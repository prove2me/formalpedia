-- Prove2me | solution 1 for Auto.aux_tensorSquareExtension_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:55:35.949297+00:00
-- url     : https://prove2.me/submissions/3dfc1f71-b77a-4a91-8eef-4eac22e34d54

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_ff.hex_17.Thm_Auto_aux_memW0_tensorSquareExtensionSucc

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k) (_hkn : k ≤ n)
    (i : Fin k) (tildeM : MKernel (k - 1)) (htildeM : MemW0 tildeM)
    (_htildeM_nonneg : ∀ y, 0 ≤ tildeM y) (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    MemW0 (tensorSquareExtension k hk i tildeM phi) := by
  cases k with
  | zero => omega
  | succ d =>
      simp only [Nat.succ_sub_one] at tildeM htildeM ⊢
      have hErase (x : RealVector (d + 1)) :
          aux_eraseVector (d + 1) hk i x = eraseVector i x := by
        funext j
        simp [aux_eraseVector, eraseVector]
      have h := aux_memW0_tensorSquareExtensionSucc d i tildeM htildeM phi hphi
      change MemW0 (fun y : RealVector (d + 1) × RealVector (d + 1) =>
        tildeM (aux_eraseVector (d + 1) hk i y.1,
          aux_eraseVector (d + 1) hk i y.2) * tensorSquare phi (y.1 i, y.2 i))
      simpa only [hErase] using h
end Auto
