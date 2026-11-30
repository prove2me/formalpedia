-- Prove2me | Theorems.hex_03.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_weight_blockWeight_343efcee1e0f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_weight_blockWeight_343efcee1e0f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:23:14.406496+00:00
-- url     : https://prove2.me/theorems/037fc074-48ab-5d9c-9da1-d92fddc7956a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span weight block Weight 343efcee1e0f: P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span weight block Weight 343efc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span weight block Weight 343efcee1e0f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span weight block Weight 343efcee1e0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHilbFnValueSpan.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHilbFnValueSpan.lean#L48-L51

import Mathlib
import Definitions.hex_90.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbFnValueSpan
import Definitions.hex_17.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHilbFnValueSpan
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.HilbFnValueSpan
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_weight_blockWeight_343efcee1e0f (m : (Σ k, ι k) →₀ ℕ) (k : K) :
    Finsupp.weight (NumbersDVR.blockWeight ι) m k = ∑ i, m ⟨k, i⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HilbFnValueSpan».«weight_blockWeight» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_weight_blockWeight_343efcee1e0f
