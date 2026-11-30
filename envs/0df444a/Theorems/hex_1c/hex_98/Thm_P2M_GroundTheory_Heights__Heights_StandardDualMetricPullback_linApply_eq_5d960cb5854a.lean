-- Prove2me | Theorems.hex_1c.hex_98.Thm_P2M_GroundTheory_Heights__Heights_StandardDualMetricPullback_linApply_eq_5d960cb5854a
-- name    : P2M_GroundTheory_Heights__Heights_StandardDualMetricPullback_linApply_eq_5d960cb5854a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:55:28.29438+00:00
-- url     : https://prove2.me/theorems/1c983a94-e074-5f02-a03e-11584c2f1c83
-- title:
--   P2 M Ground Theory Heights  Heights Standard Dual Metric Pullback lin Apply eq 5d960cb5854a: P2 M Ground Theory Heights  Heights Standard Dual Metric Pullback lin Apply eq 5d960cb5854a
-- statement:
--   The P2 M Ground Theory Heights  Heights Standard Dual Metric Pullback lin Apply eq 5d960cb5854a construction uses the P2 M Ground Theory Heights  Heights Standard Dual Metric Pullback lin Apply eq 5d960cb5854a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStdMetricPull.lean#L18-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStdMetricPull.lean#L18-L44

import Mathlib
import Definitions.hex_89.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_SingleMemDualLatticeStandard
import Definitions.hex_5d.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualPtsOnPlane
import Definitions.hex_52.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStdMetricPull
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 NumberField Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StandardDualMetricPullback
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
omit [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StandardDualMetricPullback_linApply_eq_5d960cb5854a (b : Module.Basis T ℤ (dualLattice (HermLattice.standard K i)))
    (hb : Function.Bijective (Matrix.mulVecLin (dualEmbMatrix b))) (z : (Σ _ : Unit, T) → ℂ) (j : Fin i) :
    linApply (ι₂ := PBlk i) (dualStdCoordMat b) z ⟨(), j⟩ =
      ∑ τ : K →+* ℂ, dualRecover b hb (fun t => z ⟨(), t⟩) (τ, j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StandardDualMetricPullback».«linApply_eq» := P2M_GroundTheory_Heights__Heights_StandardDualMetricPullback_linApply_eq_5d960cb5854a
