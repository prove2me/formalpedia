-- Prove2me | Theorems.hex_22.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Targets_const_one_eq_snoc_98a1a8f736aa
-- name    : P2M_GroundTheory_Heights__Heights_Targets_const_one_eq_snoc_98a1a8f736aa
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:05:37.600206+00:00
-- url     : https://prove2.me/theorems/22434cdd-3257-548e-a6ce-2aff48f32c87
-- title:
--   P2 M Ground Theory Heights  Heights Targets const one eq snoc 98a1a8f736aa: P2 M Ground Theory Heights  Heights Targets const one eq snoc 98a1a8f736aa
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets const one eq snoc 98a1a8f736aa construction uses the P2 M Ground Theory Heights  Heights Targets const one eq snoc 98a1a8f736aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/Positivity.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/Positivity.lean#L73-L77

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
variable {K : Type u} [Fintype K] {ι : K → Type v} [∀ k, Fintype (ι k)] {F : Type w} [Field F]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_Targets_const_one_eq_snoc_98a1a8f736aa (n : ℕ) :
    (fun _ _ => (1 : ℤ) : Fin (n + 1) → K → ℤ) =
      Fin.snoc (α := fun _ => K → ℤ) (fun _ _ => 1) (fun _ => 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«const_one_eq_snoc» := P2M_GroundTheory_Heights__Heights_Targets_const_one_eq_snoc_98a1a8f736aa
