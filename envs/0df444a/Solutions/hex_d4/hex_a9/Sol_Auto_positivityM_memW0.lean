-- Prove2me | solution 1 for Auto.positivityM_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:02:01.420628+00:00
-- url     : https://prove2.me/submissions/db0a7457-ada3-48bb-941f-d7f0295b7723

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_fa.hex_6e.Thm_Auto_aux_tensorSquareExtension_memW0

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (i : Fin k) (tildeM : MKernel (k - 1)) (htildeM : MemW0 tildeM)
    (htildeM_nonneg : ∀ y, 0 ≤ tildeM y) (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    MemW0 (tensorSquareExtension k hk i tildeM phi) :=
  aux_tensorSquareExtension_memW0 n k hk hkn i tildeM htildeM htildeM_nonneg phi hphi
end Auto
