-- Prove2me | Theorems.hex_3e.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_mConeMap_homog_aecbc84f8639
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_mConeMap_homog_aecbc84f8639
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:58:19.82349+00:00
-- url     : https://prove2.me/theorems/3e8cea5f-ef3b-5f18-8365-7c638d02bc41
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric m Cone Map homog aecbc84f8639: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric m Cone Map homog aecbc84f8639
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric m Cone Map homog aecbc84f8639 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric m Cone Map homog aecbc84f8639 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L128-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L128-L146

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_mConeMap_homog_aecbc84f8639 (y : (Σ k, ι k) → Ω) {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d) :
    mConeMap y g = MvPolynomial.C (aeval y g) * ∏ k, (MvPolynomial.X k : MvPolynomial K Ω) ^ d k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«mConeMap_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_mConeMap_homog_aecbc84f8639
