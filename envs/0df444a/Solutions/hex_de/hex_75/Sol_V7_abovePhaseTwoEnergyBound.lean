-- Prove2me | solution 1 for V7.abovePhaseTwoEnergyBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:42:19.539712+00:00
-- url     : https://prove2.me/submissions/62cc5573-1cd6-4d0c-a635-9949db0ddb40

import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Definitions.hex_c0.hex_ee.Def_V7_Proofs_Stage4AboveTwoDualPhase_PhaseBounds
import Theorems.hex_1d.hex_9f.Thm_V7_Stage4AboveTwoDualPhase_phaseTwoEnergyBound

set_option autoImplicit true
open V7
namespace V7
theorem _root_.solution (p : ℝ) (hp : 2 < p)
    (n : ℕ) (hn : 1 ≤ n) (delta : ℝ) (hdelta : 0 < delta)
    (data : AboveDualPhaseData p d n)
    (hass : AboveDualPhaseAssumptions data)
    (hgap0 : data.oracle.value (data.q 0) -
      sInf (Set.range data.oracle.value) ≤ delta)
    (hu : data.u = Stage4AboveTwoDualPhase.plateauU p
      (delta ^ (conjugateExponent p) / conjugateExponent p) n)
    (hdw : data.dw = Stage4AboveTwoDualPhase.plateauDw p
      (delta ^ (conjugateExponent p) / conjugateExponent p) n) :
    aboveHstar p (data.oracle.gradient (data.q n)) ≤
      delta /
        (aboveGrowthConstant p *
          (delta ^ (conjugateExponent p) / conjugateExponent p) ^
            aboveBudgetExponent p *
          (n : ℝ) ^ ((p + 2) / p)) +
      (delta ^ (conjugateExponent p) / conjugateExponent p) / 2 :=
  Stage4AboveTwoDualPhase.phaseTwoEnergyBound p hp n hn delta hdelta data hass
    hgap0 hu hdw
end V7
