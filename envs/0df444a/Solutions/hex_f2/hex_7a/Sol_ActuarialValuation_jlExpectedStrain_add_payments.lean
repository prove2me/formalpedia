-- Prove2me | solution 1 for ActuarialValuation.jlExpectedStrain_add_payments
-- status  : ACCEPTED   (prove)
-- author  : @waitingintime
-- created : 2026-10-12T06:23:03.726723+00:00
-- url     : https://prove2.me/submissions/724e6831-7c67-444f-9f34-8c22ff97b07c

import Mathlib
import Definitions.hex_6e.hex_a1.Def_actuarial_jlGuaranteedPayment
import Definitions.hex_be.hex_8c.Def_actuarial_jlReversionaryPayment
import Definitions.hex_c6.hex_42.Def_actuarial_jlMortalityProfit
import Definitions.hex_92.hex_e7.Def_actuarial_jlActualStrain
import Definitions.hex_49.hex_97.Def_actuarial_jlExpectedStrain
import Definitions.hex_7a.hex_ed.Def_actuarial_jlProbability
import Definitions.hex_da.hex_3b.Def_actuarial_jlStateStrain
import Definitions.hex_c7.hex_9e.Def_actuarial_jlPostPremiumFund
import Definitions.hex_14.hex_7d.Def_actuarial_jlOutcomeBenefit
import Definitions.hex_c5.hex_b3.Def_actuarial_jlOutcomeReserve
import Definitions.hex_5b.hex_af.Def_actuarial_jlFirstDeath
import Definitions.hex_22.hex_11.Def_actuarial_jlAtLeastOneAlive
import Definitions.hex_fb.hex_b2.Def_actuarial_jlBothDead
import Definitions.hex_8e.hex_49.Def_actuarial_jlOnlyYAlive
import Definitions.hex_9a.hex_67.Def_actuarial_jlOnlyXAlive
import Definitions.hex_08.hex_97.Def_actuarial_jlBothAlive
set_option autoImplicit false
noncomputable section
open ActuarialValuation
theorem solution (px py : ℝ) (benefit extra reserve : Fin 4 → ℝ) (available : ℝ) : jlExpectedStrain px py (fun s => benefit s+extra s) reserve available=jlExpectedStrain px py benefit reserve available+(∑ s : Fin 4, jlProbability px py s*extra s) := by
  classical

  simp [jlGuaranteedPayment, jlReversionaryPayment, jlMortalityProfit, jlActualStrain, jlExpectedStrain, jlProbability, jlStateStrain, jlPostPremiumFund, jlOutcomeBenefit, jlOutcomeReserve, jlFirstDeath, jlAtLeastOneAlive, jlBothDead, jlOnlyYAlive, jlOnlyXAlive, jlBothAlive, Fin.sum_univ_succ] <;> ring

#print axioms solution
