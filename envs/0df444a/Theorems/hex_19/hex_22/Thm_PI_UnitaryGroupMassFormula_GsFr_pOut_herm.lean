-- Prove2me | Theorems.hex_19.hex_22.Thm_PI_UnitaryGroupMassFormula_GsFr_pOut_herm
-- name    : PI.UnitaryGroupMassFormula.GsFr.pOut_herm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:56:49.195148+00:00
-- url     : https://prove2.me/theorems/19224ce5-b364-59b8-aa04-9b43fc97e8b6
-- title:
--   Gs Fr: p Out herm
-- statement:
--   The Gs Fr construction uses the p Out herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HmSelfRe.lean#L152-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HmSelfRe.lean#L152-L156

import Definitions.hex_68.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_IsotropicSubspaceEqPrimed
import Definitions.hex_a9.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HmSelfRe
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

theorem PI.UnitaryGroupMassFormula.GsFr.pOut_herm (u z v : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) u (pOut k r z v) =
      herm (Hpk k r) u v - star (herm (Hpk k r) v z / herm (Hpk k r) z z) * herm (Hpk k r) u z := by sorry
