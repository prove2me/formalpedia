-- Prove2me | Theorems.hex_02.hex_6f.Thm_V7_Stage4AboveTwoPrimalRepair_primalResidual_lower
-- name    : V7.Stage4AboveTwoPrimalRepair.primalResidual_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:26:31.163335+00:00
-- url     : https://prove2.me/theorems/026f7a13-b946-4e13-839b-8a40fbaaaf1d
-- title:
--   Stage4 Above Two Primal Repair: primal Residual lower
-- statement:
--   The Stage4 Above Two Primal Repair construction uses the primal Residual lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoPrimalRepair/PrimalEnergy.lean#L332-L352
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoPrimalRepair/PrimalEnergy.lean#L332-L352

import Definitions.hex_89.hex_91.Def_V7_Proofs_Stage4AboveTwo_PrimalResidual
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_59.hex_dd.Def_V7_Proofs_Stage4AboveTwoPrimalRepair_PrimalEnergy
set_option autoImplicit true
open V7 V7.Stage4AboveTwoPrimalRepair

theorem V7.Stage4AboveTwoPrimalRepair.primalResidual_lower (p : ℝ) (hp : 2 < p) (n : ℕ)
    (data : AbovePrimalPhaseData p d n)
    (hcoeff : AboveCoefficientAssumptions n data.u data.dw
      data.alpha data.c data.b) :
    primalResidual p n data ≥ -aboveErrorSum p n data.u data.dw := by sorry
