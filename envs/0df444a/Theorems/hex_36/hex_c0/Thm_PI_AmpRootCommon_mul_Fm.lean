-- Prove2me | Theorems.hex_36.hex_c0.Thm_PI_AmpRootCommon_mul_Fm
-- name    : PI.AmpRootCommon.mul_Fm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:32:44.008355+00:00
-- url     : https://prove2.me/theorems/36c0b800-5e71-4b14-bca4-0b30e9e3bf11
-- title:
--   Amp Root Common: mul Fm
-- statement:
--   The Amp Root Common construction uses the mul Fm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupBasics/FlagMatLower.lean#L116-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupBasics/FlagMatLower.lean#L116-L196

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpRootCommon
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}

theorem PI.AmpRootCommon.mul_Fm {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    {a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (ha : a ∈ Nset k r) :
    a * Fm k r z = Fm k r z * flagMat k r z a := by sorry
