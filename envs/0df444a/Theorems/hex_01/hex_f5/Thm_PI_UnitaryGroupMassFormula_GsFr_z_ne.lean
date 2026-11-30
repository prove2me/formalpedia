-- Prove2me | Theorems.hex_01.hex_f5.Thm_PI_UnitaryGroupMassFormula_GsFr_z_ne
-- name    : PI.UnitaryGroupMassFormula.GsFr.z_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:03:09.21613+00:00
-- url     : https://prove2.me/theorems/01f56648-00ad-596d-a03c-8c079593826e
-- title:
--   Gs Fr: z ne
-- statement:
--   The Gs Fr construction uses the z ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HmSelfRe.lean#L136-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HmSelfRe.lean#L136-L140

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

theorem PI.UnitaryGroupMassFormula.GsFr.z_ne {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) : z ≠ 0 := by sorry
