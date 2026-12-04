-- Prove2me | solution 1 for GlobalTheory.TwoLattices.Cover.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:17:49.003971+00:00
-- url     : https://prove2.me/submissions/ddce7744-171a-4919-aff1-af06d474262c

import Mathlib
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfCover
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_b0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexCj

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
theorem _root_.solution {Γ H H' : Subgroup G} (h : Cover Γ H') (hle : H' ≤ H) : Cover Γ H := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, fun g => by obtain ⟨s, hs, γ, κ, hκ, e⟩ := hS g; exact ⟨s, hs, γ, κ, hle hκ, e⟩⟩
end Cover
end GlobalTheory.TwoLattices
