-- Prove2me | Theorems.hex_21.hex_40.Thm_P2M_GroundTheory_Heights__Heights_CurveIsOrbit_exists_algHom_algebraicClosure_0f92ad65444a
-- name    : P2M_GroundTheory_Heights__Heights_CurveIsOrbit_exists_algHom_algebraicClosure_0f92ad65444a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:42:26.58033+00:00
-- url     : https://prove2.me/theorems/21408296-6b08-5b03-a064-3e8696ef3430
-- title:
--   P2 M Ground Theory Heights  Heights Curve Is Orbit exists alg Hom algebraic Closure 0f92ad65444a: P2 M Ground Theory Heights  Heights Curve Is Orbit exists alg Hom algebraic Closure 0f92ad65444a
-- statement:
--   The P2 M Ground Theory Heights  Heights Curve Is Orbit exists alg Hom algebraic Closure 0f92ad65444a construction uses the P2 M Ground Theory Heights  Heights Curve Is Orbit exists alg Hom algebraic Closure 0f92ad65444a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/PCurveIsOrbit.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/PCurveIsOrbit.lean#L41-L48

import Mathlib
import Definitions.hex_b0.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_CurveIsOrbit
import Definitions.hex_83.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_MemMCoordIdealIffOfIsWeightedHomogeneous
import Definitions.hex_50.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseChart
import Definitions.hex_46.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitCurve
import Definitions.hex_89.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveIsOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial ReciprocityTheory.ChartRestriction.G
noncomputable section
open GroundTheory.Heights₂.Heights.CurveIsOrbit
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem P2M_GroundTheory_Heights__Heights_CurveIsOrbit_exists_algHom_algebraicClosure_0f92ad65444a (B : Type*) [CommRing B] [Nontrivial B] [Algebra ℚ B]
    [Algebra.FiniteType ℚ B] : Nonempty (B →ₐ[ℚ] AlgebraicClosure ℚ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CurveIsOrbit».«exists_algHom_algebraicClosure» := P2M_GroundTheory_Heights__Heights_CurveIsOrbit_exists_algHom_algebraicClosure_0f92ad65444a
