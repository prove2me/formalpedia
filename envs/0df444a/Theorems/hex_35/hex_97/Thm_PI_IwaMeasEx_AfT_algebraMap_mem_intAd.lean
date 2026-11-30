-- Prove2me | Theorems.hex_35.hex_97.Thm_PI_IwaMeasEx_AfT_algebraMap_mem_intAd
-- name    : PI.IwaMeasEx.AfT.algebraMap_mem_intAd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:43:09.183316+00:00
-- url     : https://prove2.me/theorems/3597dd45-4223-5faa-b1b2-de362ad8dacf
-- title:
--   Af T: algebra Map mem int Ad
-- statement:
--   The Af T construction uses the algebra Map mem int Ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdelesExt.lean#L320-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdelesExt.lean#L320-L323

import Definitions.hex_9c.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_SecondCountableOfOpenSubgroups
import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem PI.IwaMeasEx.AfT.algebraMap_mem_intAd (r : 𝓞 I.F) :
    algebraMap I.F (Af I.F) (algebraMap (𝓞 I.F) I.F r) ∈ Formalism.UG.intAd I.F := by sorry
