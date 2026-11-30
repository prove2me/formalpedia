-- Prove2me | Theorems.hex_48.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_mem_chartLatQ_ed93a348c927
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_mem_chartLatQ_ed93a348c927
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:33:08.813875+00:00
-- url     : https://prove2.me/theorems/48a2ed1c-b050-50fb-90b6-aeae1dfa557c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel mul mem chart Lat Q ed93a348c927: P2 M Ground Theory Heights  Heights Hilbert Samuel mul mem chart Lat Q ed93a348c927
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel mul mem chart Lat Q ed93a348c927 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel mul mem chart Lat Q ed93a348c927 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHyperplaneSectionBound.lean#L19-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHyperplaneSectionBound.lean#L19-L36

import Mathlib
import Definitions.hex_72.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHyperplaneSectionBound
import Definitions.hex_35.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHyperplaneQuotientBound
import Definitions.hex_79.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHyperplaneSectionBound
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
  {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k}
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_mem_chartLatQ_ed93a348c927 (b : K → ℤ) {t : Ω} (ht : t ∈ chartLatQ y (b - 1) 1) :
    (∏ k, y ⟨k, c k⟩) * t ∈ chartLatQ y b 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«mul_mem_chartLatQ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_mem_chartLatQ_ed93a348c927
