-- Prove2me | Theorems.hex_12.hex_1e.Thm_V7_Stage4AboveTwoPrimalRepair_primalPotential_identity
-- name    : V7.Stage4AboveTwoPrimalRepair.primalPotential_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:26:37.733334+00:00
-- url     : https://prove2.me/theorems/121ed7e5-3ac5-4614-b990-a4bd05e45186
-- title:
--   Stage4 Above Two Primal Repair: primal Potential identity
-- statement:
--   The Stage4 Above Two Primal Repair construction uses the primal Potential identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoPrimalRepair/PrimalEnergy.lean#L354-L669
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoPrimalRepair/PrimalEnergy.lean#L354-L669

import Definitions.hex_89.hex_91.Def_V7_Proofs_Stage4AboveTwo_PrimalResidual
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_59.hex_dd.Def_V7_Proofs_Stage4AboveTwoPrimalRepair_PrimalEnergy
set_option autoImplicit true
open V7 V7.Stage4AboveTwoPrimalRepair

theorem V7.Stage4AboveTwoPrimalRepair.primalPotential_identity (p : ℝ) (hp : 2 < p)
    (n : ℕ) (data : AbovePrimalPhaseData p d n)
    (hass : AbovePrimalPhaseAssumptions data) (z : Point d) :
    primalPotential p n data z =
      data.u n * (data.oracle.value (data.x n) - data.oracle.value z) +
        aboveH p z + aboveHstar p (data.s n) -
        O3.pairing (data.s n) z + primalResidual p n data := by sorry
