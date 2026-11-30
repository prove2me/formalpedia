-- Prove2me | Theorems.hex_11.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionSupBound_exists_lower_e278142375e1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionSupBound_exists_lower_e278142375e1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:47.294821+00:00
-- url     : https://prove2.me/theorems/119b93e1-4059-5b88-a092-1614acb6ce0c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Sup Bound exists lower e278142375e1: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Sup Bound exists lower e278142375e1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Sup Bound exists lower e278142375e1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Sup Bound exists lower e278142375e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionSupBound.lean#L24-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionSupBound.lean#L24-L61

import Mathlib
import Definitions.hex_b2.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionSupBound
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_03.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionSupBound
import Theorems.hex_52.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_exists_lower_c1c230e75b6a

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionSupBound
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionSupBound_exists_lower_e278142375e1 (A : HermLine ι) (hA : ContinuousOn A.h {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0}) (c : ∀ k, ι k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : (Σ k, ι k) → ℂ, (∀ k i, ‖z ⟨k, i⟩‖ ≤ ‖z ⟨k, c k⟩‖) →
      (∀ k, z ⟨k, c k⟩ ≠ 0) → ∏ k, ‖z ⟨k, c k⟩‖ ^ A.a k ≤ M * A.h z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionSupBound».«exists_lower» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionSupBound_exists_lower_e278142375e1
