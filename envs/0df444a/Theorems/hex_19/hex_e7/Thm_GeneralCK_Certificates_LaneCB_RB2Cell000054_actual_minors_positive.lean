-- Prove2me | Theorems.hex_19.hex_e7.Thm_GeneralCK_Certificates_LaneCB_RB2Cell000054_actual_minors_positive
-- name    : GeneralCK.Certificates.LaneCB.RB2Cell000054.actual_minors_positive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-25T14:19:44.135909+00:00
-- url     : https://prove2.me/theorems/19e7122e-5f9d-40c5-a008-0964ead3fcd3
-- title:
--   Correction matrix positivity on RB2 cell 000054
-- statement:
--   For real u and rho in the cell's specified closed intervals, with rho < 1, the correction matrix at (H(u), H(u + rho * (1/2 - u))) has strictly positive first diagonal entry and determinant. The exact endpoints appear in the formal statement.
-- source:
--   https://github.com/dpwoodru/general-courtade-kumar-lean/releases/tag/v1.0

import Definitions.hex_01.hex_ec.Def_GeneralCK_correction_minors
import Definitions.hex_ad.hex_9f.Def_GeneralCK_statement

open Set
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem GeneralCK.Certificates.LaneCB.RB2Cell000054.actual_minors_positive {u rho : ℝ} (hu : u∈Icc (261/2560:ℝ) (131/1280))
    (hr : rho∈Icc (31/256:ℝ) (319/2560)) (hr1 : rho < 1) :
    0 < _root_.GeneralCK.Correction.Mleft (_root_.GeneralCK.H u) (_root_.GeneralCK.H (u+rho*(1/2-u))) ∧
    0 < _root_.GeneralCK.Correction.Mdet (_root_.GeneralCK.H u) (_root_.GeneralCK.H (u+rho*(1/2-u))) := by sorry
