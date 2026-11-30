-- Prove2me | Theorems.hex_43.hex_4d.Thm_Auto_aux_memW0_positivityKernel
-- name    : Auto.aux_memW0_positivityKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:18:01.77273+00:00
-- url     : https://prove2.me/theorems/434d44e8-034a-528e-9403-16cf820bd4e3
-- title:
--   Auto: aux mem W0 positivity Kernel
-- statement:
--   Auxiliary `W₀` closure for the kernel in the positivity proposition.  It is a
--   coordinate-fibre integral of $\rho\otimes\phi\otimes\phi$ after the explicit
--   affine shear `aux_positivityKernelShear`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9307-L9337
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9307-L9337

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_memW0_positivityKernel (k : ℕ) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) (i : Fin (k + 1)) :
    MemW0 (positivityKernel k rho phi i) := by sorry
