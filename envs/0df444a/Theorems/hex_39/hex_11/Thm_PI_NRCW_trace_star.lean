-- Prove2me | Theorems.hex_39.hex_11.Thm_PI_NRCW_trace_star
-- name    : PI.NRCW.trace_star
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:45:15.393889+00:00
-- url     : https://prove2.me/theorems/3911e3e6-ed28-59e1-adbf-9988d134957f
-- title:
--   NRCW: trace star
-- statement:
--   The NRCW construction uses the trace star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/Development.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/Development.lean#L51-L53

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_7f.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_IsLoUniConjTranspose
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.PairValDefs Matrix IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem PI.NRCW.trace_star (a : K) : Algebra.trace ℚ K (star a) = Algebra.trace ℚ K a := by sorry
