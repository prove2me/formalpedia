-- Prove2me | Theorems.hex_16.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_latCombo_eq_49751b09e7bd
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_latCombo_eq_49751b09e7bd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:17:09.33912+00:00
-- url     : https://prove2.me/theorems/16cac9f1-f00a-5afd-9a46-48299384c292
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Chart lat Combo eq 49751b09e7bd: P2 M Ground Theory Heights  Heights Stacked Exceptional Chart lat Combo eq 49751b09e7bd
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Chart lat Combo eq 49751b09e7bd construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Chart lat Combo eq 49751b09e7bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcChart.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcChart.lean#L89-L92

import Mathlib
import Definitions.hex_df.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChartParts
import Definitions.hex_40.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCycle
import Definitions.hex_48.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcChart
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalChart
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
variable {F F' : HermLattice K i}
omit [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_latCombo_eq_49751b09e7bd (b' : Module.Basis T ℤ (dualLattice F')) (c : T → ℤ) :
    latCombo b' c = ((b'.equivFun.symm c : dualLattice F') : Fin i → K) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalChart».«latCombo_eq» := P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_latCombo_eq_49751b09e7bd
