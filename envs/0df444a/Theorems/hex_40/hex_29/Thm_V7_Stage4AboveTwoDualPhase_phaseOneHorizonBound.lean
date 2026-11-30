-- Prove2me | Theorems.hex_40.hex_29.Thm_V7_Stage4AboveTwoDualPhase_phaseOneHorizonBound
-- name    : V7.Stage4AboveTwoDualPhase.phaseOneHorizonBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:22:36.652461+00:00
-- url     : https://prove2.me/theorems/4029d393-1fde-55c0-956d-80467f02fcef
-- title:
--   Stage4 Above Two Dual Phase: phase One Horizon Bound
-- statement:
--   The Stage4 Above Two Dual Phase construction uses the phase One Horizon Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/PhaseBounds.lean#L116-L136
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/PhaseBounds.lean#L116-L136

import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Definitions.hex_c0.hex_ee.Def_V7_Proofs_Stage4AboveTwoDualPhase_PhaseBounds
set_option autoImplicit true
open V7 V7.Stage4AboveTwoDualPhase

theorem V7.Stage4AboveTwoDualPhase.phaseOneHorizonBound (p : ℝ) (hp : 2 < p) (delta : ℝ)
    (hdelta : 0 < delta)
    (n : ℕ)
    (hn : n = Nat.ceil ((aboveHp p / delta) ^ (p / (p + 2))))
    (data : AbovePrimalPhaseData p d n)
    (hass : AbovePrimalPhaseAssumptions data) (z : Point d)
    (hzstar : data.oracle.value z = data.fstar)
    (hznorm : lpNorm p z ≤ 1)
    (hu : data.u = plateauU p (1 / p) n)
    (hdw : data.dw = plateauDw p (1 / p) n) :
    data.oracle.value (data.x n) - data.fstar ≤ delta := by sorry
