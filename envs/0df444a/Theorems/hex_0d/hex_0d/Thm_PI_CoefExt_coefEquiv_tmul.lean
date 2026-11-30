-- Prove2me | Theorems.hex_0d.hex_0d.Thm_PI_CoefExt_coefEquiv_tmul
-- name    : PI.CoefExt.coefEquiv_tmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:35:36.086368+00:00
-- url     : https://prove2.me/theorems/0d0d81b7-e99c-5343-bad1-142b11bb1cec
-- title:
--   Coef Ext: coef Equiv tmul
-- statement:
--   The Coef Ext construction uses the coef Equiv tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CoefficientBaseChange/FinrankIInfKerEquiv.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CoefficientBaseChange/FinrankIInfKerEquiv.lean#L46-L48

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

theorem PI.CoefExt.coefEquiv_tmul (c : LL') (v : Fin k → LL) (b : BB) :
    coefEquiv (c ⊗ₜ[LL] (v ⊗ₜ[Qp] b)) = (fun i => v i • c) ⊗ₜ[Qp] b := by sorry
