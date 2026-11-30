-- Prove2me | Theorems.hex_28.hex_85.Thm_PI_IwaMeasEx_AfT_norm_le_one_of_mem_int
-- name    : PI.IwaMeasEx.AfT.norm_le_one_of_mem_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:44:11.509662+00:00
-- url     : https://prove2.me/theorems/288502ad-e3bf-5725-866d-7b813c4556a9
-- title:
--   Af T: norm le one of mem int
-- statement:
--   The Af T construction uses the norm le one of mem int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdelesExt.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdelesExt.lean#L44-L46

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
variable (F : Type) [Field F] [NumberField F]

theorem PI.IwaMeasEx.AfT.norm_le_one_of_mem_int (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F)
    (h : x ∈ v.adicCompletionIntegers F) : ‖x‖ ≤ 1 := by sorry
