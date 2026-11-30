-- Prove2me | solution 1 for PositivityTheory.HtPt.Flagb.exists_lead
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:33:17.788051+00:00
-- url     : https://prove2.me/submissions/718df93e-ea0f-4208-b23f-5431ea2e3aaf

import Mathlib
import Definitions.hex_cb.hex_30.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbAlg
import Definitions.hex_87.hex_4e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open AlgebraicGeometry CategoryTheory NumberField GlobalTheory.CompanionTheory.Ar
variable {Ω L : Type} [Field Ω] [AddCommGroup L] [Module Ω L]
namespace PositivityTheory.HtPt.Flagb
theorem _root_.solution {r : ℕ} (b₀ b : Fin r → L) (hF : ∀ i, flagStep Ω b i = flagStep Ω b₀ i) (i : Fin r) :
    ∃ τ : Ω, b i - τ • b₀ i ∈ flagStep Ω b₀ i := by
  have h1 : b i ∈ flagStep Ω b₀ (i + 1) := by
    rw [← hF]; exact Submodule.subset_span ⟨i, by simp, rfl⟩
  have h2 : b₀ '' {k | (k : ℕ) < i + 1} = insert (b₀ i) (b₀ '' {k | (k : ℕ) < i}) := by
    rw [← Set.image_insert_eq]
    congr 1
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Fin.ext_iff]
    omega
  unfold flagStep at h1
  rw [h2, Submodule.mem_span_insert] at h1
  obtain ⟨a, z, hz, h⟩ := h1
  exact ⟨a, by rw [h, add_sub_cancel_left]; exact hz⟩
end PositivityTheory.HtPt.Flagb
