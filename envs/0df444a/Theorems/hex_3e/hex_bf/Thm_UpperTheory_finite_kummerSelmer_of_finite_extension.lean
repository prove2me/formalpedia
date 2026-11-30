-- Prove2me | Theorems.hex_3e.hex_bf.Thm_UpperTheory_finite_kummerSelmer_of_finite_extension
-- name    : UpperTheory.finite_kummerSelmer_of_finite_extension
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:15:19.070918+00:00
-- url     : https://prove2.me/theorems/3ebf352e-5704-5d8f-afc9-d3edeb058b5c
-- title:
--   Upper Theory: finite kummer Selmer of finite extension
-- statement:
--   The Upper Theory construction uses the finite kummer Selmer of finite extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FiniteKummerSelmerOfFiniteExtension.lean#L24-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FiniteKummerSelmerOfFiniteExtension.lean#L24-L62

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_4b.hex_bb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteKernelPowClassesOfPrimitiveRoot
import Definitions.hex_45.hex_dc.Def_GroundTheory_FunctionField_PlaceAbove
import Definitions.hex_61.hex_da.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteKummerSelmerOfFiniteExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.FunctionField UpperTheory.Et.Sel
open scoped TensorProduct

theorem UpperTheory.finite_kummerSelmer_of_finite_extension :
    ∀ (k K K' : Type) [Field k] [IsAlgClosed k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] [IsFunctionField k K] [IsFunctionField k K'] (q : ℕ) [NeZero q], IsUnit (q : k) → FinCls q (SelAll k K' q) → FinCls q (SelAll k K q) := by sorry
