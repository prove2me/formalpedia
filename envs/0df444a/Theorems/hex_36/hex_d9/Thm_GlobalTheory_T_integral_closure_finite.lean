-- Prove2me | Theorems.hex_36.hex_d9.Thm_GlobalTheory_T_integral_closure_finite
-- name    : GlobalTheory.T.integral_closure_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:27:18.739804+00:00
-- url     : https://prove2.me/theorems/36d9f2e1-74ee-4418-9e59-fcf2c77e301a
-- title:
--   T: integral closure finite
-- statement:
--   The T construction uses the integral closure finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntegralClosureFiniteStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntegralClosureFiniteStatement.lean#L10-L11

import Mathlib
import Definitions.hex_e3.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralClosureFinite
import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_80.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralClosureFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_closure_finite : ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra.EssFiniteType ℤ A] (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra A L] [IsScalarTower A K L], Module.Finite A (integralClosure A L) := by sorry
