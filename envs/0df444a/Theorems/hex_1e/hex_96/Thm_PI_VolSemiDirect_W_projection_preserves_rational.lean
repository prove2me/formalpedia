-- Prove2me | Theorems.hex_1e.hex_96.Thm_PI_VolSemiDirect_W_projection_preserves_rational
-- name    : PI.VolSemiDirect.W.projection_preserves_rational
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:30:41.191164+00:00
-- url     : https://prove2.me/theorems/1e962910-0cbe-446b-9234-67b6dbb5bc2b
-- title:
--   W: projection preserves rational
-- statement:
--   The W construction uses the projection preserves rational property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ProjRat.lean#L193-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ProjRat.lean#L193-L197

import Mathlib
import Definitions.hex_f0.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjStep
import Definitions.hex_ab.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField
open scoped TensorProduct Matrix

theorem PI.VolSemiDirect.W.projection_preserves_rational : PiRat := by sorry
