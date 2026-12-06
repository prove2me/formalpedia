-- Prove2me | solution 1 for GlobalTheory.TwoLattices.mass_pos
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:39:15.436153+00:00
-- url     : https://prove2.me/submissions/64ea0d46-64bc-43c3-9ee0-5253cbb0b076

import Mathlib
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfCover
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_b0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexCj
import Theorems.hex_b7.hex_40.Thm_GlobalTheory_TwoLattices_Cover_reps
import Theorems.hex_af.hex_c9.Thm_GlobalTheory_TwoLattices_dsum_eq
import Theorems.hex_7c.hex_22.Thm_GlobalTheory_TwoLattices_ind_left
import Theorems.hex_99.hex_3d.Thm_GlobalTheory_TwoLattices_ind_right
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
theorem solution {Δ Γ H : Subgroup G} (hΓ : Γ ≤ Δ) (hc : Cover Γ H) (hf : ∀ t, Finite (stabQ Γ H t)) :
    ∃ m : ℝ, 0 < m ∧ dsum Γ H (ind Δ H 1) = m := by
  obtain ⟨T, hT⟩ := hc.reps
  refine ⟨∑ t ∈ T, ((Nat.card (stabQ Γ H t) : ℝ))⁻¹ * if ∃ δ ∈ Δ, ∃ κ ∈ H, t = δ * 1 * κ then 1 else 0, ?_, ?_⟩
  · obtain ⟨t, ⟨ht, γ, κ, hκ, e⟩, -⟩ := hT 1
    refine Finset.sum_pos' (fun s _ => by positivity) ⟨t, ht, ?_⟩
    have e' : t = (γ : G)⁻¹ * 1 * κ⁻¹ := by rw [e]; group
    rw [if_pos ⟨(γ : G)⁻¹, Δ.inv_mem (hΓ γ.2), κ⁻¹, H.inv_mem hκ, e'⟩, mul_one]
    haveI := hf t
    exact inv_pos.2 (Nat.cast_pos.2 Nat.card_pos)
  · rw [dsum_eq hT (fun γ => ind_left (hΓ γ.2)) (fun κ hκ => ind_right hκ), wsum]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold ind
    split_ifs <;> simp
