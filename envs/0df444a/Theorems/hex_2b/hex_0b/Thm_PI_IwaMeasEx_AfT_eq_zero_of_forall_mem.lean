-- Prove2me | Theorems.hex_2b.hex_0b.Thm_PI_IwaMeasEx_AfT_eq_zero_of_forall_mem
-- name    : PI.IwaMeasEx.AfT.eq_zero_of_forall_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:44:09.178404+00:00
-- url     : https://prove2.me/theorems/2b0b4c68-2c6f-5b71-bf4b-8ea3336720be
-- title:
--   Af T: eq zero of forall mem
-- statement:
--   The Af T construction uses the eq zero of forall mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdelesExt.lean#L78-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdelesExt.lean#L78-L96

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

theorem PI.IwaMeasEx.AfT.eq_zero_of_forall_mem (x : Af F)
    (h : ∀ N : ℕ, 1 ≤ N → ∃ z ∈ Formalism.UG.intAd F, x = (N : Af F) * z) : x = 0 := by sorry
