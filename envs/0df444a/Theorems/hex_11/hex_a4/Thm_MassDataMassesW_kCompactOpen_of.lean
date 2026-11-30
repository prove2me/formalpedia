-- Prove2me | Theorems.hex_11.hex_a4.Thm_MassDataMassesW_kCompactOpen_of
-- name    : MassDataMassesW.kCompactOpen_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:54:46.685887+00:00
-- url     : https://prove2.me/theorems/11a46e7f-3ce8-553a-bf7c-e1f5a69aa55f
-- title:
--   Mass Data Masses W: k Compact Open of
-- statement:
--   The Mass Data Masses W construction uses the k Compact Open of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/IsCompactStabGLHat.lean#L125-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/IsCompactStabGLHat.lean#L125-L138

import Definitions.hex_63.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_TensLiftSelf
import Definitions.hex_f6.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsCompactStabGLHat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub KCptW

theorem MassDataMassesW.kCompactOpen_of (hO : LatHatOpen) (hC : LatHatCompact) : KCompactOpen := by sorry
