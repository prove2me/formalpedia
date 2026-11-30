-- Prove2me | Theorems.hex_32.hex_40.Thm_PI_UnitaryGroupMassFormula_GsFr_ginv_xcofL_esI
-- name    : PI.UnitaryGroupMassFormula.GsFr.ginv_xcofL_esI
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:57:54.889088+00:00
-- url     : https://prove2.me/theorems/3240abb7-7e6f-500c-a27d-63d964649ce7
-- title:
--   Gs Fr: ginv xcof L es I
-- statement:
--   The Gs Fr construction uses the ginv xcof L es I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/AdjugateLastEntrySum.lean#L58-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/AdjugateLastEntrySum.lean#L58-L71

import Definitions.hex_a0.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermBvecEI
import Definitions.hex_4f.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_AdjugateLastEntrySum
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

theorem PI.UnitaryGroupMassFormula.GsFr.ginv_xcofL_esI (z z' : Fin (2 * r + k + 1) → ℂ) {y : B.Mat k r} (hy : y ∈ B.GV k r) (a : Fin r) :
    (y⁻¹ *ᵥ xcofL k r z z' y) (esI k r a) = 0 := by sorry
