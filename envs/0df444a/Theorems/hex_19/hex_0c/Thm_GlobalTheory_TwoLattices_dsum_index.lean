-- Prove2me | Theorems.hex_19.hex_0c.Thm_GlobalTheory_TwoLattices_dsum_index
-- name    : GlobalTheory.TwoLattices.dsum_index
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:42:48.668011+00:00
-- url     : https://prove2.me/theorems/190c4544-1306-5db7-a344-4399e6632049
-- title:
--   Two Lattices: dsum index
-- statement:
--   The Two Lattices construction uses the dsum index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RelIndexCj.lean#L92-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RelIndexCj.lean#L92-L99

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

theorem GlobalTheory.TwoLattices.dsum_index {Γ H H' : Subgroup G} (hle : H' ≤ H) (hne : H'.relIndex H ≠ 0) (hc : Cover Γ H') {Φ : G → ℂ}
    (hl : ∀ (γ : Γ) g, Φ ((γ : G) * g) = Φ g) (hr : ∀ κ ∈ H, ∀ g, Φ (g * κ) = Φ g) :
    dsum Γ H' Φ = (H'.relIndex H : ℂ) * dsum Γ H Φ := by sorry
