-- Prove2me | solution 1 for GlobalTheory.TwoLattices.Cover.of_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:32:50.20656+00:00
-- url     : https://prove2.me/submissions/16b9670e-7d00-44df-acae-642f00629ab4

import Mathlib
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfCover
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_b0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexCj
import Theorems.hex_9a.hex_ce.Thm_GlobalTheory_ClassPet_exists_cosetReps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ClassRefine GlobalTheory.ClassPet
noncomputable section
open GlobalTheory GlobalTheory.TwoLattices
open scoped Classical
variable {G : Type} [Group G]
namespace GlobalTheory.TwoLattices
namespace Cover
theorem _root_.solution {Γ H H' : Subgroup G} (h : Cover Γ H) (hne : H'.relIndex H ≠ 0) : Cover Γ H' := by
  rw [← Subgroup.inf_relIndex_right] at hne
  obtain ⟨U, -, hU, -⟩ := exists_cosetReps (inf_le_right : H' ⊓ H ≤ H) hne
  obtain ⟨S, hS⟩ := h
  refine ⟨(S ×ˢ U).image fun p => p.1 * p.2, fun g => ?_⟩
  obtain ⟨t, ht, γ, κ, hκ, e⟩ := hS g
  obtain ⟨u, ⟨hu, hu'⟩, -⟩ := hU κ hκ
  exact ⟨t * u, Finset.mem_image.2 ⟨(t, u), Finset.mem_product.2 ⟨ht, hu⟩, rfl⟩, γ, u⁻¹ * κ, hu'.1, by rw [e]; group⟩
end Cover
end GlobalTheory.TwoLattices
