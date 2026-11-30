-- Prove2me | Theorems.hex_30.hex_31.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_exists_isSectionValue_b613f51c7706
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_exists_isSectionValue_b613f51c7706
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:09.351227+00:00
-- url     : https://prove2.me/theorems/3031e466-aef6-5fee-ab7f-b1e720d7cb83
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Separated Small Count exists is Section Value b613f51c7706: P2 M Ground Theory Heights  Heights Hilbert Samuel Separated Small Count exists is Sectio
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Separated Small Count exists is Section Value b613f51c7706 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Separated Small Count exists is Section Value b613f51c7706 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSeparatedSmallCount.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSeparatedSmallCount.lean#L80-L83

import Mathlib
import Definitions.hex_a3.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSeparatedSmallCount
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_6e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPacking
import Definitions.hex_c2.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSeparatedSmallCount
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
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SeparatedSmallCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_exists_isSectionValue_b613f51c7706 {y : (Σ k, ι k) → Ω} {a : K → ℤ} {τ : ℕ} {s : Ω} {z : (Σ k, ι k) → ℂ}
    (hs : s ∈ chartLat y a τ) (hz : z ∈ mcPts (mCoordIdeal y)) : ∃ v, IsSectionValue y a τ s z v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SeparatedSmallCount».«exists_isSectionValue» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SeparatedSmallCount_exists_isSectionValue_b613f51c7706
