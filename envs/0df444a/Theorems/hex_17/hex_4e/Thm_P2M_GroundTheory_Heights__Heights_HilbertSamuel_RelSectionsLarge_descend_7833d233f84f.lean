-- Prove2me | Theorems.hex_17.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelSectionsLarge_descend_7833d233f84f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelSectionsLarge_descend_7833d233f84f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:24:51.835506+00:00
-- url     : https://prove2.me/theorems/174e1645-2d7b-575f-b31c-d9a8060a608e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Sections Large descend 7833d233f84f: P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Sections Large descend 7833d233f84f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Sections Large descend 7833d233f84f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Sections Large descend 7833d233f84f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelSectionsLarge.lean#L27-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelSectionsLarge.lean#L27-L75

import Mathlib
import Definitions.hex_ab.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelSectionsLarge
import Definitions.hex_4a.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelChartPoly
import Definitions.hex_b9.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelOneStep
import Definitions.hex_08.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelSectionsLarge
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.RelSectionsLarge

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelSectionsLarge_descend_7833d233f84f {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    (R : Subalgebra ℤ Ω) (y : (Σ k, ι k) → Ω) (c0 : ∀ k, ι k) (n₁ : ℕ)
    (hstep : ∀ b : K → ℕ, (∀ k, n₁ ≤ b k) → ∀ k0 : K,
      ∀ t ∈ relChartLat R y (fun k => (b k : ℤ)) 1, y ⟨k0, c0 k0⟩ * t ∈ relSecM R y (b + Pi.single k0 1) →
        t ∈ relSecM R y b) :
    ∀ (m : ℕ) (e : K → ℕ), ∑ k, e k = m → ∀ b : K → ℕ, (∀ k, n₁ ≤ b k) →
      ∀ s ∈ relChartLat R y (fun k => (b k : ℤ)) 1,
        s * ∏ k, y ⟨k, c0 k⟩ ^ e k ∈ relSecM R y (b + e) → s ∈ relSecM R y b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RelSectionsLarge».«descend» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelSectionsLarge_descend_7833d233f84f
