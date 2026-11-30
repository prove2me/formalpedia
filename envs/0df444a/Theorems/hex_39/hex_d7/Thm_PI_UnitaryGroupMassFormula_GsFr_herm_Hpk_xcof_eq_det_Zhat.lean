-- Prove2me | Theorems.hex_39.hex_d7.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_Hpk_xcof_eq_det_Zhat
-- name    : PI.UnitaryGroupMassFormula.GsFr.herm_Hpk_xcof_eq_det_Zhat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:32:41.459985+00:00
-- url     : https://prove2.me/theorems/39d778be-26b5-520e-807a-4a8a6aa38f34
-- title:
--   Gs Fr: herm Hpk xcof eq det Zhat
-- statement:
--   The Gs Fr construction uses the herm Hpk xcof eq det Zhat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/XiHermitianCofactorDet.lean#L239-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/XiHermitianCofactorDet.lean#L239-L248

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}

theorem PI.UnitaryGroupMassFormula.GsFr.herm_Hpk_xcof_eq_det_Zhat (z z' : Fin (2 * r + k + 1) → ℂ) (y : B.Mat k r) :
    herm (Hpk k r) (xcof k r z z' y) z = (Zhat k r z z' y).det := by sorry
