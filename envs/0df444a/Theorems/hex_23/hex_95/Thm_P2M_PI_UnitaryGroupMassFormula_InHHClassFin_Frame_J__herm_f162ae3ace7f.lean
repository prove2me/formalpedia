-- Prove2me | Theorems.hex_23.hex_95.Thm_P2M_PI_UnitaryGroupMassFormula_InHHClassFin_Frame_J__herm_f162ae3ace7f
-- name    : P2M_PI_UnitaryGroupMassFormula_InHHClassFin_Frame_J__herm_f162ae3ace7f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:34:10.55594+00:00
-- url     : https://prove2.me/theorems/2395be3c-71b3-4779-8f83-797041eb0db8
-- title:
--   P2 M PI Unitary Group Mass Formula In HHClass Fin Frame J  herm f162ae3ace7f: P2 M PI Unitary Group Mass Formula In HHClass Fin Frame J  herm f162ae3ace7f
-- statement:
--   The P2 M PI Unitary Group Mass Formula In HHClass Fin Frame J  herm f162ae3ace7f construction uses the P2 M PI Unitary Group Mass Formula In HHClass Fin Frame J  herm f162ae3ace7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianClassFiniteness/HformSumRight.lean#L127-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianClassFiniteness/HformSumRight.lean#L127-L134

import Definitions.hex_62.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_Development
import Definitions.hex_6f.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_HformSumRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.UG PI.InHHClassFin
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InHHClassFin
variable {I : Formalism.MainNotions.S.AutInst} {S : Set (Fin I.n → I.E)}

theorem P2M_PI_UnitaryGroupMassFormula_InHHClassFin_Frame_J__herm_f162ae3ace7f (fr : Frame I S) : IsHerm (I.cm.sig : I.E →+* I.E) fr.J' := by sorry

alias «PI».«UnitaryGroupMassFormula».«InHHClassFin».«Frame».«J'_herm» := P2M_PI_UnitaryGroupMassFormula_InHHClassFin_Frame_J__herm_f162ae3ace7f
