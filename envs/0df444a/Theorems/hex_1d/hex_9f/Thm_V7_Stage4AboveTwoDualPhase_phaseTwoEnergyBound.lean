-- Prove2me | Theorems.hex_1d.hex_9f.Thm_V7_Stage4AboveTwoDualPhase_phaseTwoEnergyBound
-- name    : V7.Stage4AboveTwoDualPhase.phaseTwoEnergyBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:12.561027+00:00
-- url     : https://prove2.me/theorems/1d9f9f50-2c1f-435c-a810-f2dc80bc8a24
-- title:
--   Stage4 Above Two Dual Phase: phase Two Energy Bound
-- statement:
--   The Stage4 Above Two Dual Phase construction uses the phase Two Energy Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/PhaseBounds.lean#L138-L186
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/PhaseBounds.lean#L138-L186

import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Definitions.hex_c0.hex_ee.Def_V7_Proofs_Stage4AboveTwoDualPhase_PhaseBounds
set_option autoImplicit true
open V7 V7.Stage4AboveTwoDualPhase

theorem V7.Stage4AboveTwoDualPhase.phaseTwoEnergyBound (p : ℝ) (hp : 2 < p) (n : ℕ) (hn : 1 ≤ n)
    (delta : ℝ) (hdelta : 0 < delta)
    (data : AboveDualPhaseData p d n)
    (hass : AboveDualPhaseAssumptions data)
    (hgap0 : data.oracle.value (data.q 0) -
      sInf (Set.range data.oracle.value) ≤ delta)
    (hu : data.u = plateauU p
      (delta ^ (conjugateExponent p) / conjugateExponent p) n)
    (hdw : data.dw = plateauDw p
      (delta ^ (conjugateExponent p) / conjugateExponent p) n) :
    aboveHstar p (data.oracle.gradient (data.q n)) ≤
      delta /
        (aboveGrowthConstant p *
          (delta ^ (conjugateExponent p) / conjugateExponent p) ^
            (aboveBudgetExponent p) *
          (n : ℝ) ^ ((p + 2) / p)) +
      (delta ^ (conjugateExponent p) / conjugateExponent p) / 2 := by sorry
