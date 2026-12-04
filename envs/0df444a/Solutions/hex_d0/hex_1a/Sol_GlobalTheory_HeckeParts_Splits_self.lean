-- Prove2me | solution 1 for GlobalTheory.HeckeParts.Splits.self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:23:30.242155+00:00
-- url     : https://prove2.me/submissions/a154c87d-a803-473b-a05f-3e693f587e57

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Definitions.hex_03.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DcOpCommOfCommute

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Bridge Formalism.L2.Col
open GlobalTheory GlobalTheory.HeckeParts
variable {G : Type} [Group G] {J Q L : Subgroup G}
namespace GlobalTheory.HeckeParts
namespace Splits
theorem _root_.solution (h : Splits Q J L) (hJ : J ≤ Q) :
    ∀ k ∈ J, ∃ k₁ ∈ J, ∃ k₂ ∈ J, k₁ ∈ L ∧ k = k₁ * k₂ ∧ ∀ l ∈ L, Commute k₂ l := by
  intro k hk
  obtain ⟨k₁, h₁, k₂, hL, e, hc⟩ := h k (hJ hk)
  refine ⟨k₁, h₁, k₂, ?_, hL, e, hc⟩
  have : k₂ = k₁⁻¹ * k := by rw [e]; group
  rw [this]
  exact J.mul_mem (J.inv_mem h₁) hk
end Splits
end GlobalTheory.HeckeParts
