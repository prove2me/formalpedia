-- Prove2me | Theorems.hex_23.hex_a9.Thm_PI_CoefExt_iInf_ker_map_equiv
-- name    : PI.CoefExt.iInf_ker_map_equiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:55:21.072556+00:00
-- url     : https://prove2.me/theorems/23a9f44e-2818-48cc-8447-4b5eefeb258c
-- title:
--   Coef Ext: i Inf ker map equiv
-- statement:
--   The Coef Ext construction uses the i Inf ker map equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CoefficientBaseChange/FinrankIInfKerEquiv.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CoefficientBaseChange/FinrankIInfKerEquiv.lean#L13-L27

import Mathlib
import Definitions.hex_c1.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefCrys
import Definitions.hex_46.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_InvBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open PI PI.CoefExt
variable {R X Y : Type} [Field R] [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y] {ι : Type}

theorem PI.CoefExt.iInf_ker_map_equiv (e : X ≃ₗ[R] Y) (S : ι → X →ₗ[R] X) (S' : ι → Y →ₗ[R] Y)
    (h : ∀ g x, e (S g x) = S' g (e x)) :
    (⨅ g, LinearMap.ker (S' g - LinearMap.id) : Submodule R Y)
      = (⨅ g, LinearMap.ker (S g - LinearMap.id) : Submodule R X).map (e : X →ₗ[R] Y) := by sorry
