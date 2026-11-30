-- Prove2me | Theorems.hex_41.hex_68.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_eq_of_le_of_lt_135f83cb4ebf
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_eq_of_le_of_lt_135f83cb4ebf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:40:50.121482+00:00
-- url     : https://prove2.me/theorems/4168f05a-ea7e-5072-bbe7-98166e68a567
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle eq of le of lt 135f83cb4ebf: P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle eq of le of lt 135f83cb4ebf
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle eq of le of lt 135f83cb4ebf construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle eq of le of lt 135f83cb4ebf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L20-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L20-L38

import Mathlib
import Definitions.hex_b6.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcReduced
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_40.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCycle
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalCycle
variable {A : Type*} [CommRing A] [IsNoetherianRing A]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_eq_of_le_of_lt_135f83cb4ebf {Γ W Q : Ideal A} [hΓ : Γ.IsPrime] {x : A} (hW : W ∈ (Γ ⊔ Ideal.span {x}).minimalPrimes)
    [hQ : Q.IsPrime] (hΓQ : Γ ≤ Q) (hQW : Q < W) : Q = Γ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCycle».«eq_of_le_of_lt» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_eq_of_le_of_lt_135f83cb4ebf
