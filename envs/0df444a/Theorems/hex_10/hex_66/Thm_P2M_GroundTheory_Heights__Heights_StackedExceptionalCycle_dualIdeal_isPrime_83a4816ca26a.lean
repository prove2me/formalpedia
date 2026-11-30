-- Prove2me | Theorems.hex_10.hex_66.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_dualIdeal_isPrime_83a4816ca26a
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_dualIdeal_isPrime_83a4816ca26a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:04:50.550851+00:00
-- url     : https://prove2.me/theorems/1066a002-047a-54dc-95de-37fe1f6e1ae5
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle dual Ideal is Prime 83a4816ca26a: P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle dual Ideal is Prime 83a4816ca26a
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle dual Ideal is Prime 83a4816ca26a construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Cycle dual Ideal is Prime 83a4816ca26a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCycle.lean#L100-L102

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
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F' : HermLattice K i} {T : Type} [Fintype T]
  [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_dualIdeal_isPrime_83a4816ca26a (b' : Module.Basis T ℤ (dualLattice F')) : (dualIdeal b').IsPrime := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCycle».«dualIdeal_isPrime» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_dualIdeal_isPrime_83a4816ca26a
