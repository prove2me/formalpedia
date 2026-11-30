-- Prove2me | Theorems.hex_41.hex_16.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_exists_latCombo_5d77b9845298
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_exists_latCombo_5d77b9845298
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:23:18.498708+00:00
-- url     : https://prove2.me/theorems/41160939-0572-4999-aee8-b38459d80fd4
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Chart exists lat Combo 5d77b9845298: P2 M Ground Theory Heights  Heights Stacked Exceptional Chart exists lat Combo 5d77b9845298
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Chart exists lat Combo 5d77b9845298 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Chart exists lat Combo 5d77b9845298 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcChart.lean#L96-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcChart.lean#L96-L105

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_exists_latCombo_5d77b9845298 (b : Module.Basis T ℤ (dualLattice F)) (b' : Module.Basis T ℤ (dualLattice F'))
    {a : T → ℤ} (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) {ψ : Fin i → K}
    (hψ : ψ ∈ dualLattice F) : ∃ e : T → ℤ, ψ = latCombo b' fun s => e s * a s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalChart».«exists_latCombo» := P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_exists_latCombo_5d77b9845298
