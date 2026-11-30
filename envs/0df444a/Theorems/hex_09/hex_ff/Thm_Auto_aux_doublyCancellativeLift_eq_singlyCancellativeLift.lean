-- Prove2me | Theorems.hex_09.hex_ff.Thm_Auto_aux_doublyCancellativeLift_eq_singlyCancellativeLift
-- name    : Auto.aux_doublyCancellativeLift_eq_singlyCancellativeLift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:37:42.101449+00:00
-- url     : https://prove2.me/theorems/09ff4ff7-15fe-5bcc-adb1-c7b5b96d872c
-- title:
--   Auto: aux doubly Cancellative Lift eq singly Cancellative Lift
-- statement:
--   Auxiliary successor-normalized identification of the doubly-cancellative lift
--   with the existing singly-cancellative lift in Proposition
--   `Auto.doublyCancellativeKernel_memW0`.  It lets
--   `doublyCancellativeCauchySchwarz_bound` reuse the single-lift expansion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7432-L7448
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7432-L7448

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

theorem Auto.aux_doublyCancellativeLift_eq_singlyCancellativeLift
    (k J : ℕ) (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ) :
    doublyCancellativeLift (k + 1) J (by omega) rho phi =
      singlyCancellativeLift k J rho phi := by sorry
