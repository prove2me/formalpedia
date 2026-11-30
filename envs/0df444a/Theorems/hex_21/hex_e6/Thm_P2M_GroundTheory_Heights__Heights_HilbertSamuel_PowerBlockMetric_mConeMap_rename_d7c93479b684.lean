-- Prove2me | Theorems.hex_21.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_mConeMap_rename_d7c93479b684
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_mConeMap_rename_d7c93479b684
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:58:19.405813+00:00
-- url     : https://prove2.me/theorems/21e6643f-f1f0-5164-8ca7-e65809109a4a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric m Cone Map rename d7c93479b684: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric m Cone Map rename d7c93479b6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric m Cone Map rename d7c93479b684 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric m Cone Map rename d7c93479b684 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L366-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L366-L373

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_mConeMap_rename_d7c93479b684 (y : (Σ k, ι k) → Ω) {N : ℕ} (v : Fin N → Ω) (f : MRing ι) :
    mConeMap (addBlock y v) (rename (oldIdx N) f) = rename (R := Ω) some (mConeMap y f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«mConeMap_rename» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_mConeMap_rename_d7c93479b684
