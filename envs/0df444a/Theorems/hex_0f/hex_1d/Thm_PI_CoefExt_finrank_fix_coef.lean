-- Prove2me | Theorems.hex_0f.hex_1d.Thm_PI_CoefExt_finrank_fix_coef
-- name    : PI.CoefExt.finrank_fix_coef
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:55:23.228396+00:00
-- url     : https://prove2.me/theorems/0f1dc284-44aa-4d88-817a-c38e68c9933c
-- title:
--   Coef Ext: finrank fix coef
-- statement:
--   The Coef Ext construction uses the finrank fix coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CoefficientBaseChange/FinrankIInfKerEquiv.lean#L76-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CoefficientBaseChange/FinrankIInfKerEquiv.lean#L76-L84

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
variable {Qp LL LL' BB : Type} [Field Qp] [Field LL] [Field LL'] [Algebra Qp LL] [Algebra Qp LL']
  [Algebra LL LL'] [IsScalarTower Qp LL LL'] [AddCommGroup BB] [Module Qp BB] {k : ℕ}

theorem PI.CoefExt.finrank_fix_coef (hI : InvBaseChange) {G : Type} (M : G → Matrix (Fin k) (Fin k) LL)
    (β : G → BB →ₗ[Qp] BB) :
    Module.finrank LL' (⨅ g, LinearMap.ker (actT ((M g).map (algebraMap LL LL')) (β g) - LinearMap.id) :
        Submodule LL' ((Fin k → LL') ⊗[Qp] BB))
      = Module.finrank LL (⨅ g, LinearMap.ker (actT (M g) (β g) - LinearMap.id) :
        Submodule LL ((Fin k → LL) ⊗[Qp] BB)) := by sorry
