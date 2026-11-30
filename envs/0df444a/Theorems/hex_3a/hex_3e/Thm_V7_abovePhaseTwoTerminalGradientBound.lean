-- Prove2me | Theorems.hex_3a.hex_3e.Thm_V7_abovePhaseTwoTerminalGradientBound
-- name    : V7.abovePhaseTwoTerminalGradientBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:23:00.24008+00:00
-- url     : https://prove2.me/theorems/3a3e3944-7a9a-5d8a-b52d-bc5032a916e5
-- title:
--   V7: above Phase Two Terminal Gradient Bound
-- statement:
--   The V7 construction uses the above Phase Two Terminal Gradient Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/PhaseBounds.lean#L345-L362
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/PhaseBounds.lean#L345-L362

import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Definitions.hex_c0.hex_ee.Def_V7_Proofs_Stage4AboveTwoDualPhase_PhaseBounds
set_option autoImplicit true
open V7

theorem V7.abovePhaseTwoTerminalGradientBound (p : ℝ) (hp : 2 < p)
    (delta : ℝ) (hdelta : 0 < delta)
    (n : ℕ)
    (hn : n = Nat.ceil ((aboveJp p / delta) ^ (p / (p + 2))))
    (data : AboveDualPhaseData p d n)
    (hass : AboveDualPhaseAssumptions data)
    (hgap0 : data.oracle.value (data.q 0) -
      sInf (Set.range data.oracle.value) ≤ delta)
    (hu : data.u = Stage4AboveTwoDualPhase.plateauU p
      (delta ^ (conjugateExponent p) / conjugateExponent p) n)
    (hdw : data.dw = Stage4AboveTwoDualPhase.plateauDw p
      (delta ^ (conjugateExponent p) / conjugateExponent p) n) :
    aboveHstar p (data.oracle.gradient (data.q n)) ≤
        delta ^ (conjugateExponent p) / conjugateExponent p ∧
      lpNorm (conjugateExponent p)
        (data.oracle.gradient (data.q n)) ≤ delta := by sorry
