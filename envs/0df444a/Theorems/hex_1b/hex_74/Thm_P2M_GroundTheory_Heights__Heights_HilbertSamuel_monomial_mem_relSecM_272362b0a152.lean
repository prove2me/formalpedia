-- Prove2me | Theorems.hex_1b.hex_74.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_monomial_mem_relSecM_272362b0a152
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_monomial_mem_relSecM_272362b0a152
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:23:26.444753+00:00
-- url     : https://prove2.me/theorems/1b746900-9525-5011-bea2-f0e81b9dfbf5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel monomial mem rel Sec M 272362b0a152: P2 M Ground Theory Heights  Heights Hilbert Samuel monomial mem rel Sec M 272362b0a152
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel monomial mem rel Sec M 272362b0a152 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel monomial mem rel Sec M 272362b0a152 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsRelSecM.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsRelSecM.lean#L18-L20

import Mathlib
import Definitions.hex_a9.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelLatticeFinite
import Definitions.hex_6a.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelSecM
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
noncomputable section
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {Ω : Type*} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_monomial_mem_relSecM_272362b0a152 (R : Subalgebra ℤ Ω) (y : (Σ k, ι k) → Ω) {b : K → ℕ} (μ : (Σ k, ι k) → ℕ)
    (hμ : ∀ k, ∑ i, μ ⟨k, i⟩ = b k) : ∏ p, y p ^ μ p ∈ relSecM R y b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«monomial_mem_relSecM» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_monomial_mem_relSecM_272362b0a152
