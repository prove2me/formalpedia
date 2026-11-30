-- Prove2me | Theorems.hex_38.hex_d4.Thm_Auto_aux_integrable_mToKDiagonalRaw
-- name    : Auto.aux_integrable_mToKDiagonalRaw
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:29:18.26754+00:00
-- url     : https://prove2.me/theorems/38d4d2cb-7a90-50d0-9dce-b5ab30aa0898
-- title:
--   Auto: aux integrable m To KDiagonal Raw
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It supplies the Fubini integrability certificate
--   for the raw diagonal-convolution calculation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2391-L2435
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2391-L2435

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_integrable_mToKDiagonalRaw (k : ℕ) (hk : 1 ≤ k)
    (rho : MKernel k) (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (i : Fin k) (z : RealVector k × ℝ) :
    Integrable (fun pq : RealVector (k - 1) × ℝ =>
      rho (aux_diagonalShift (mToKPoint k hk z pq.1) i pq.2) * phi pq.2) := by sorry
