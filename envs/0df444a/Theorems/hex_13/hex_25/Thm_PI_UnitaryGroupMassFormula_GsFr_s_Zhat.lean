-- Prove2me | Theorems.hex_13.hex_25.Thm_PI_UnitaryGroupMassFormula_GsFr_s_Zhat
-- name    : PI.UnitaryGroupMassFormula.GsFr.s_Zhat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:40:30.387304+00:00
-- url     : https://prove2.me/theorems/1325f5ea-b8b0-5a07-bd7b-2ec55bf1adca
-- title:
--   Gs Fr: s Zhat
-- statement:
--   The Gs Fr construction uses the s Zhat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/SMulVec.lean#L111-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/SMulVec.lean#L111-L114

import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Definitions.hex_9b.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_SMulVec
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
variable {k r : ℕ}

theorem PI.UnitaryGroupMassFormula.GsFr.s_Zhat (z z' : Fin (2 * r + k + 1) → ℂ) {Y : E → B.Mat k r} (hY : Sm Y s) (a b : Fin (r + 1)) :
    Sm (fun x => Zhat k r z z' (Y x) a b) s := by sorry
