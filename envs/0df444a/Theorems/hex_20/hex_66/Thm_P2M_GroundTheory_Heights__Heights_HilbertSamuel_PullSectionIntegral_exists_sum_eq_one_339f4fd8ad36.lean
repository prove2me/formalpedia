-- Prove2me | Theorems.hex_20.hex_66.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullSectionIntegral_exists_sum_eq_one_339f4fd8ad36
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullSectionIntegral_exists_sum_eq_one_339f4fd8ad36
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:39:55.725275+00:00
-- url     : https://prove2.me/theorems/2066b882-e2a8-58ec-becf-6fd8fdee973e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Section Integral exists sum eq one 339f4fd8ad36: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Section Integral exists sum eq one 339f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Section Integral exists sum eq one 339f4fd8ad36 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Section Integral exists sum eq one 339f4fd8ad36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullSectionIntegral.lean#L46-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullSectionIntegral.lean#L46-L98

import Mathlib
import Definitions.hex_50.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullSectionIntegral
import Definitions.hex_fa.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullSectionIntegral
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullSectionIntegral
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullSectionIntegral_exists_sum_eq_one_339f4fd8ad36 [CharZero Ω] (P : Ideal (MRing ι)) (y' : (Σ k, ι k) → Ω) (c : ∀ k, ι k)
    (hc : ∀ k, y' ⟨k, c k⟩ = 1) (hP : ∀ f ∈ P, aeval y' f = 0) {n : ℕ} (L : Fin n → MRing ι)
    (hL : ∀ z ∈ mcPts P, ∃ j, eval z (map (Int.castRingHom ℂ) (L j)) ≠ 0) :
    ∃ b : Fin n → MvPolynomial (Σ k, ι k) ℚ, ∑ i, aeval y' (b i) * aeval y' (L i) = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullSectionIntegral».«exists_sum_eq_one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullSectionIntegral_exists_sum_eq_one_339f4fd8ad36
