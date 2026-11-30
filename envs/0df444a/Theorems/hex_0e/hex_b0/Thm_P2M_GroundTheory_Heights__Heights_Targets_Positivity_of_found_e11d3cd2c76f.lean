-- Prove2me | Theorems.hex_0e.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_Targets_Positivity_of_found_e11d3cd2c76f
-- name    : P2M_GroundTheory_Heights__Heights_Targets_Positivity_of_found_e11d3cd2c76f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:05:34.830453+00:00
-- url     : https://prove2.me/theorems/0eb07ace-b0e2-5de9-a82d-8a4cf3563772
-- title:
--   P2 M Ground Theory Heights  Heights Targets Positivity of found e11d3cd2c76f: P2 M Ground Theory Heights  Heights Targets Positivity of found e11d3cd2c76f
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Positivity of found e11d3cd2c76f construction uses the P2 M Ground Theory Heights  Heights Targets Positivity of found e11d3cd2c76f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/Positivity.lean#L101-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/Positivity.lean#L101-L106

import Mathlib
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_56.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsMonomialNotMem
import Definitions.hex_8d.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsSegreDivisor
import Definitions.hex_f6.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_Positivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
universe u v w

theorem P2M_GroundTheory_Heights__Heights_Targets_Positivity_of_found_e11d3cd2c76f (hS : SegreDivisor.Statement.{u, v, w}) {K : Type u} [Fintype K]
    (F : Type w) [Field F] (ι : K → Type v) [∀ k, Fintype (ι k)] :
    ReciprocityTheory.ChartRestriction.G.AI.I1.PositivityStatement F ι := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«Positivity».«of_found» := P2M_GroundTheory_Heights__Heights_Targets_Positivity_of_found_e11d3cd2c76f
