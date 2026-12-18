-- Prove2me | Theorems.hex_32.hex_18.Thm_UpperTheory_finite_fiber_of_finiteType_parameter_ring
-- name    : UpperTheory.finite_fiber_of_finiteType_parameter_ring
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:36:04.157488+00:00
-- url     : https://prove2.me/theorems/3218dd2f-4804-5970-b512-61085ea4b0c7
-- title:
--   Upper Theory: finite fiber of finite Type parameter ring
-- statement:
--   The Upper Theory construction uses the finite fiber of finite Type parameter ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FiniteFiberOfFiniteTypeParameterRing.lean#L15-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FiniteFiberOfFiniteTypeParameterRing.lean#L15-L84

import Mathlib
import Definitions.hex_4a.hex_86.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TcoMem
import Definitions.hex_23.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibFiniteAndSep
import Definitions.hex_e4.hex_c6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteFiberOfFiniteTypeParameterRing
import Theorems.hex_e1.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_fib
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PD
set_option autoImplicit false
noncomputable section

theorem UpperTheory.finite_fiber_of_finiteType_parameter_ring :
    ∀ (F K : Type) [Field F] [Field K] [Algebra ℂ F] [Algebra ℂ K] [Algebra F K] [IsScalarTower ℂ F K]
      (d : ℕ) (x : Fin (d + 1) → F), IsPd ℂ x → Algebra.FiniteType ℂ (rB ℂ K x {0}) →
      Finite (fib ℂ K x) := by sorry
