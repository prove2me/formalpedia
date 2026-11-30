-- Prove2me | Theorems.hex_03.hex_cd.Thm_UpperTheory_module_finite_integralClosure_finiteExt_perfect
-- name    : UpperTheory.module_finite_integralClosure_finiteExt_perfect
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:32:42.364547+00:00
-- url     : https://prove2.me/theorems/03cdf776-4dcd-4d50-90ce-8785b47a20d1
-- title:
--   Upper Theory: module finite integral Closure finite Ext perfect
-- statement:
--   The Upper Theory construction uses the module finite integral Closure finite Ext perfect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ModuleFiniteIntegralClosureFiniteExtPerfect.lean#L98-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ModuleFiniteIntegralClosureFiniteExtPerfect.lean#L98-L160

import Mathlib
import Definitions.hex_ac.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsProperCurveThroughPoint
import Definitions.hex_91.hex_ab.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ModuleFiniteIntegralClosureFiniteExtPerfect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.module_finite_integralClosure_finiteExt_perfect :
    ∀ (k A K F : Type) [Field k] [PerfectField k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
        [Field K] [Algebra A K] [IsFractionRing A K] [Field F] [Algebra K F] [Algebra A F] [IsScalarTower A K F]
        [FiniteDimensional K F], Module.Finite A (integralClosure A F) := by sorry
