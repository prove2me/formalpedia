-- Prove2me | Theorems.hex_2f.hex_b4.Thm_PI_UnitaryGroupMassFormula_CntFormula_orbitFinite_of
-- name    : PI.UnitaryGroupMassFormula.CntFormula.orbitFinite_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:55:43.668668+00:00
-- url     : https://prove2.me/theorems/2fb49e07-45ac-58f1-bb83-42efdf1600a2
-- title:
--   Cnt Formula: orbit Finite of
-- statement:
--   The Cnt Formula construction uses the orbit Finite of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/OrbitFiniteOf.lean#L13-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/OrbitFiniteOf.lean#L13-L35

import Mathlib
import Definitions.hex_f7.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFDefs
import Definitions.hex_36.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OrbitFiniteOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.orbitFinite_of (hA : UnipotentIntegralIsGroup) (hB : OrbitReps) : OrbitFinite := by sorry
