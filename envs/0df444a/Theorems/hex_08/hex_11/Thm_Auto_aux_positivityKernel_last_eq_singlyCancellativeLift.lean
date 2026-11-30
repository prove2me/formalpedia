-- Prove2me | Theorems.hex_08.hex_11.Thm_Auto_aux_positivityKernel_last_eq_singlyCancellativeLift
-- name    : Auto.aux_positivityKernel_last_eq_singlyCancellativeLift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:12.452202+00:00
-- url     : https://prove2.me/theorems/0811e4c9-a638-4f2d-a6be-f93b0192ba4d
-- title:
--   Auto: aux positivity Kernel last eq singly Cancellative Lift
-- statement:
--   Auxiliary identification of the final-coordinate positivity kernel with the
--   one-summand singly-cancellative lift.  This exposes the pre-existing square
--   identity for the final-coordinate case.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9827-L9843
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9827-L9843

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

theorem Auto.aux_positivityKernel_last_eq_singlyCancellativeLift
    (k : ℕ) (rho : KKernel k) (hrho_nonneg : ∀ u, 0 ≤ rho u)
    (phi : ℝ → ℝ) :
    positivityKernel k rho phi (Fin.last k) =
      singlyCancellativeLift k 1 (fun _ => rho) (fun _ => phi) := by sorry
