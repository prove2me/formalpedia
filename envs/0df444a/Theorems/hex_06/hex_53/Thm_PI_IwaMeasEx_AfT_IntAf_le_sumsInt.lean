-- Prove2me | Theorems.hex_06.hex_53.Thm_PI_IwaMeasEx_AfT_IntAf_le_sumsInt
-- name    : PI.IwaMeasEx.AfT.IntAf_le_sumsInt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:23:37.333651+00:00
-- url     : https://prove2.me/theorems/065310df-d1f8-53bd-9a8b-a55184d9171c
-- title:
--   Af T: Int Af le sums Int
-- statement:
--   The Af T construction uses the Int Af le sums Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdelesExt.lean#L308-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdelesExt.lean#L308-L318

import Definitions.hex_9c.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_SecondCountableOfOpenSubgroups
import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.AfT
open NumberField IsDedekindDomain Matrix Topology Filter
open scoped TensorProduct
open Formalism.MainNotions.S
variable (I : AutInst)

theorem PI.IwaMeasEx.AfT.IntAf_le_sumsInt {x : AEf I} (hx : x ∈ IntAf I.F I.E) : x ∈ sumsInt I := by sorry
