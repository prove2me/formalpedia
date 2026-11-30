-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.local_density_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:00:20.014633+00:00
-- url     : https://prove2.me/submissions/6958a1bb-7bb9-476e-bbe5-dfe4ebc768de

import Mathlib
import Definitions.hex_27.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_FlCoeMul
import Definitions.hex_c9.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalDensityIntegral
import Theorems.hex_d6.hex_0b.Thm_PI_UnitaryGroupMassFormula_CntFormula_fl_inj
import Theorems.hex_7c.hex_52.Thm_PI_UnitaryGroupMassFormula_CntFormula_fl_fact
import Theorems.hex_64.hex_f6.Thm_PI_UnitaryGroupMassFormula_CntFormula_fl_den
import Theorems.hex_5a.hex_7e.Thm_PI_UnitaryGroupMassFormula_CntFormula_fl_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S
open ValuativeRel
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution : FLocO := by
  intro F E _ _ _ _ _ _ L hl _ hE ϖ hϖ
  have hinj := fl_inj L
  exact ⟨fl_local L hl hE hinj ϖ hϖ, fl_den L, fl_fact L hl hE hinj ϖ hϖ⟩
end PI.UnitaryGroupMassFormula.CntFormula
