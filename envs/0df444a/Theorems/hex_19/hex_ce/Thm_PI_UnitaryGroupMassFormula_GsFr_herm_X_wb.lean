-- Prove2me | Theorems.hex_19.hex_ce.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_X_wb
-- name    : PI.UnitaryGroupMassFormula.GsFr.herm_X_wb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:32:43.899837+00:00
-- url     : https://prove2.me/theorems/19ce065f-7f05-59a9-a626-04d5275c95cb
-- title:
--   Gs Fr: herm X wb
-- statement:
--   The Gs Fr construction uses the herm X wb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/GsFramesOfIso.lean#L102-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/GsFramesOfIso.lean#L102-L128

import Definitions.hex_70.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_FixOfPos
import Definitions.hex_26.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfIso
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

theorem PI.UnitaryGroupMassFormula.GsFr.herm_X_wb {x z : Fin (2 * r + k + 1) → ℂ} (hx : x ∈ Xsp k r) (hz : inWb k r z) : herm (Hpk k r) x z = 0 := by sorry
