-- Prove2me | Theorems.hex_48.hex_5e.Thm_PI_UnitaryGroupMassFormula_GsFr_xcofL_UW
-- name    : PI.UnitaryGroupMassFormula.GsFr.xcofL_UW
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:03:05.450154+00:00
-- url     : https://prove2.me/theorems/485e9447-ea83-5888-b3bf-ddd2c7e416af
-- title:
--   Gs Fr: xcof L UW
-- statement:
--   The Gs Fr construction uses the xcof L UW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/FixOfPos.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/FixOfPos.lean#L78-L80

import Definitions.hex_4f.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_AdjugateLastEntrySum
import Definitions.hex_70.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_FixOfPos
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

theorem PI.UnitaryGroupMassFormula.GsFr.xcofL_UW {z z' : Fin (2 * r + k + 1) → ℂ} {α β : B.Mat k r} (hα : α ∈ UWset k r z) (hβ : β ∈ UWset k r z')
    (y : B.Mat k r) : xcofL k r z z' (α * y * β) = xcofL k r z z' y := by sorry
