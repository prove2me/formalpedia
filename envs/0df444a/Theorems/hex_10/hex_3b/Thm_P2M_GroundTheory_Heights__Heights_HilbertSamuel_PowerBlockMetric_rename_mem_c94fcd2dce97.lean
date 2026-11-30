-- Prove2me | Theorems.hex_10.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_rename_mem_c94fcd2dce97
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_rename_mem_c94fcd2dce97
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:58:02.47213+00:00
-- url     : https://prove2.me/theorems/103bdd13-2c5d-52e8-92ef-ba617fc9b82a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric rename mem c94fcd2dce97: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric rename mem c94fcd2dce97
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric rename mem c94fcd2dce97 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric rename mem c94fcd2dce97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L379-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L379-L383

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_88.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMetric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_rename_mem_c94fcd2dce97 {y : (Σ k, ι k) → Ω} {N : ℕ} (v : Fin N → Ω) {f : MRing ι} (hf : f ∈ mCoordIdeal y) :
    rename (oldIdx N) f ∈ mCoordIdeal (addBlock y v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«rename_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_rename_mem_c94fcd2dce97
