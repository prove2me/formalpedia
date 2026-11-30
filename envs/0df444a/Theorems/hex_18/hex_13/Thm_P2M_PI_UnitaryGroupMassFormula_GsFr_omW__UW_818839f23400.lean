-- Prove2me | Theorems.hex_18.hex_13.Thm_P2M_PI_UnitaryGroupMassFormula_GsFr_omW__UW_818839f23400
-- name    : P2M_PI_UnitaryGroupMassFormula_GsFr_omW__UW_818839f23400
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:06:50.868786+00:00
-- url     : https://prove2.me/theorems/1813bcd9-3613-500b-981c-18871c7ccfac
-- title:
--   P2 M PI Unitary Group Mass Formula Gs Fr om W  UW 818839f23400: P2 M PI Unitary Group Mass Formula Gs Fr om W  UW 818839f23400
-- statement:
--   The P2 M PI Unitary Group Mass Formula Gs Fr om W  UW 818839f23400 construction uses the P2 M PI Unitary Group Mass Formula Gs Fr om W  UW 818839f23400 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/FixOfPos.lean#L92-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/FixOfPos.lean#L92-L99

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

theorem P2M_PI_UnitaryGroupMassFormula_GsFr_omW__UW_818839f23400 {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z') {α β : B.Mat k r}
    (hα : α ∈ UWset k r z) (hβ : β ∈ UWset k r z') (y : B.Mat k r) :
    omW' k r z z' (α * y * β) = β⁻¹ *ᵥ omW' k r z z' y := by sorry

alias «PI».«UnitaryGroupMassFormula».«GsFr».«omW'_UW» := P2M_PI_UnitaryGroupMassFormula_GsFr_omW__UW_818839f23400
