-- Prove2me | Theorems.hex_11.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_exists_chart_factor_7687a963f7b9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_exists_chart_factor_7687a963f7b9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:24:00.316567+00:00
-- url     : https://prove2.me/theorems/112e567e-7492-5c8f-bfc7-52d233137746
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound exists chart factor 7687a963f7b9: P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound exists chart factor 7687a963
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound exists chart factor 7687a963f7b9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound exists chart factor 7687a963f7b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelTorsionBound.lean#L92-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelTorsionBound.lean#L92-L112

import Mathlib
import Definitions.hex_d6.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelTorsionBound
import Definitions.hex_d9.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelTorsionBound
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.RelTorsionBound
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} [∀ k, Fintype (ι k)] {Ω : Type*} [Field Ω]
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_exists_chart_factor_7687a963f7b9 (N : ℕ) (μ : (Σ k, ι k) → ℕ) (c : ∀ k, ι k) (hc : ∀ k, N ≤ μ ⟨k, c k⟩) :
    ∃ ν : (Σ k, ι k) → ℕ, (∀ k, ∑ i, ν ⟨k, i⟩ + N = ∑ i, μ ⟨k, i⟩) ∧
      ∀ z : (Σ k, ι k) → Ω, ∏ p, z p ^ μ p = (∏ p, z p ^ ν p) * (∏ k, z ⟨k, c k⟩) ^ N := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RelTorsionBound».«exists_chart_factor» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_exists_chart_factor_7687a963f7b9
