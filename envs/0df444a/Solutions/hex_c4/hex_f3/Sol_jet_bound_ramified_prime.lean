-- Prove2me | solution 1 for jet_bound_ramified_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:24.40967+00:00
-- url     : https://prove2.me/submissions/7f02496f-e9ab-42d4-bbcd-c583b75dd0d9

import Mathlib
import Definitions.hex_27.hex_71.Def_Formalism_PeriodIntegrals_EntAtD
import Definitions.hex_a0.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_EntAtDOf
import Definitions.hex_0f.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_ExpCoeff
import Definitions.hex_32.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_Bridge
import Definitions.hex_34.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_LapComm
import Definitions.hex_59.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_MinorAff
import Definitions.hex_f6.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_SDegMul
import Definitions.hex_44.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_LapForms
import Definitions.hex_3a.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EntAtD
import Theorems.hex_ef.hex_e0.Thm_PI_EntAtD_W_entAtD_of
import Theorems.hex_bd.hex_d1.Thm_PI_EntAtD_W_pBridge
import Theorems.hex_20.hex_80.Thm_PI_EntAtD_W_pExpCoeff
import Theorems.hex_fb.hex_6e.Thm_PI_EntAtD_W_pLapComm
import Theorems.hex_1a.hex_d0.Thm_PI_EntAtD_W_pLapForms
import Theorems.hex_6f.hex_33.Thm_PI_EntAtD_W_pMinorAff
import Theorems.hex_ca.hex_0f.Thm_PI_EntAtD_W_pSDegMul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.EntAtD.EntAtD :=
  PI.EntAtD.W.entAtD_of PI.EntAtD.W.pExpCoeff PI.EntAtD.W.pBridge PI.EntAtD.W.pLapComm
    PI.EntAtD.W.pMinorAff PI.EntAtD.W.pSDegMul PI.EntAtD.W.pLapForms
