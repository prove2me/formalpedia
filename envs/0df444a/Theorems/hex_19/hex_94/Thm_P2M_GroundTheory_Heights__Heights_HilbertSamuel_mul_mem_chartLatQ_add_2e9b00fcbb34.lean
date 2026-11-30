-- Prove2me | Theorems.hex_19.hex_94.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_mem_chartLatQ_add_2e9b00fcbb34
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_mem_chartLatQ_add_2e9b00fcbb34
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:53:22.179676+00:00
-- url     : https://prove2.me/theorems/19944206-31ad-4c70-a7b9-82f8e9364bf2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel mul mem chart Lat Q add 2e9b00fcbb34: P2 M Ground Theory Heights  Heights Hilbert Samuel mul mem chart Lat Q add 2e9b00fcbb34
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel mul mem chart Lat Q add 2e9b00fcbb34 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel mul mem chart Lat Q add 2e9b00fcbb34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftQuotientBound.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftQuotientBound.lean#L20-L35

import Mathlib
import Definitions.hex_49.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftQuotientBound
import Definitions.hex_fe.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHyperplaneRegularSection
import Definitions.hex_0e.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftSectionBound
import Definitions.hex_08.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftQuotientBound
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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_mem_chartLatQ_add_2e9b00fcbb34 {B γ : K → ℤ} {g s : Ω} (hg : g ∈ chartLatQ y γ 1) (hs : s ∈ chartLatQ y B 1) :
    g * s ∈ chartLatQ y (B + γ) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«mul_mem_chartLatQ_add» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_mem_chartLatQ_add_2e9b00fcbb34
