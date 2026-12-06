-- Prove2me | Theorems.hex_15.hex_c5.Thm_GlobalTheory_TwoLattices_dsum_prop
-- name    : GlobalTheory.TwoLattices.dsum_prop
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:42:35.088805+00:00
-- url     : https://prove2.me/theorems/15c51175-9ab1-5b05-87d9-619c71d7978f
-- title:
--   Two Lattices: dsum prop
-- statement:
--   The Two Lattices construction uses the dsum prop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RelIndexCj.lean#L213-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RelIndexCj.lean#L213-L253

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

theorem GlobalTheory.TwoLattices.dsum_prop {Δ Γ Γ' K : Subgroup G} (hK : ∀ x, (cj K x).relIndex K ≠ 0) (hΓ : Γ ≤ Δ) (hΓ' : Γ' ≤ Δ)
    (hc : Cover Γ K) (hc' : Cover Γ' K) (hf : ∀ t, Finite (stabQ Γ K t)) (hf' : ∀ t, Finite (stabQ Γ' K t)) :
    ∃ c : ℝ, 0 < c ∧ ∀ Φ : G → ℂ, (∀ δ ∈ Δ, ∀ g, Φ (δ * g) = Φ g) → (∀ κ ∈ K, ∀ g, Φ (g * κ) = Φ g) →
      dsum Γ K Φ = c * dsum Γ' K Φ := by sorry
