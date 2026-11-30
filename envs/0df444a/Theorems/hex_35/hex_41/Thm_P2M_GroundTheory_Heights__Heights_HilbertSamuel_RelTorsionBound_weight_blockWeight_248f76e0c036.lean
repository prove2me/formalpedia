-- Prove2me | Theorems.hex_35.hex_41.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_weight_blockWeight_248f76e0c036
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_weight_blockWeight_248f76e0c036
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:17:30.73362+00:00
-- url     : https://prove2.me/theorems/3541506f-dc52-4f8d-8a92-353be36b94d4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound weight block Weight 248f76e0c036: P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound weight block Weight 248f76e0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound weight block Weight 248f76e0c036 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound weight block Weight 248f76e0c036 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelTorsionBound.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelTorsionBound.lean#L21-L29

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_weight_blockWeight_248f76e0c036 (μ : (Σ k, ι k) →₀ ℕ) :
    Finsupp.weight (blockWeight (ι := ι)) μ = fun k => ∑ i, μ ⟨k, i⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RelTorsionBound».«weight_blockWeight» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_weight_blockWeight_248f76e0c036
