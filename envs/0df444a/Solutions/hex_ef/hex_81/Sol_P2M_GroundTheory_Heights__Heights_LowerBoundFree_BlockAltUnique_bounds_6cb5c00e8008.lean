-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_bounds_6cb5c00e8008
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:29:53.910202+00:00
-- url     : https://prove2.me/submissions/66aa5aa8-83ca-41bf-9b32-bbc0d8c9435e

import Mathlib
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
import Definitions.hex_67.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlockAltUnique
import Theorems.hex_33.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_sum_le_of_injOn_de8616fdecd8
import Theorems.hex_fe.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_rhoBlock_apply_66edfa951eb0
import Theorems.hex_b7.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_rhoBlock_inj_0816b653d533
import Theorems.hex_26.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_card_low_26998234eb57
import Theorems.hex_52.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_card_high_e87bf077c9cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial Equiv
open GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
omit [DecidableEq Ψ]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
theorem _root_.solution (hj : j ≤ N) (b : Ψ × Fin N →₀ ℕ)
    (hinj : ∀ τ (i k : Fin N), ((i : ℕ) < j ↔ (k : ℕ) < j) → b (τ, i) = b (τ, k) → i = k)
    (hdeg : b.degree = (rhoBlock Ψ N j).degree) (τ : Ψ) (i : Fin N) :
    b (τ, i) < if (i : ℕ) < j then j else N - j := by
  by_contra hlt
  push Not at hlt
  set lo := Finset.univ.filter fun i : Fin N => (i : ℕ) < j with hlo_def
  set hi := Finset.univ.filter fun i : Fin N => ¬ (i : ℕ) < j with hhi_def
  have hlo : lo.card = j := card_low N j hj
  have hhi : hi.card = N - j := card_high N j hj
  have split : ∀ f : Fin N → ℕ, ∑ k, f k = ∑ k ∈ lo, f k + ∑ k ∈ hi, f k := fun f =>
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have klo : ∀ σ, ∑ k ∈ lo, rhoBlock Ψ N j (σ, k) ≤ ∑ k ∈ lo, b (σ, k) ∧
      ((∃ k ∈ lo, lo.card ≤ b (σ, k)) → ∑ k ∈ lo, rhoBlock Ψ N j (σ, k) < ∑ k ∈ lo, b (σ, k)) := by
    intro σ
    refine sum_le_of_injOn lo _ _ ?_ ?_ ?_
    · intro x hx y hy hxy
      simp only [hlo_def, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      exact hinj σ x y (iff_of_true hx hy) hxy
    · intro x hx y hy hxy
      simp only [hlo_def, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      exact rhoBlock_inj Ψ N j σ x y (iff_of_true hx hy) hxy
    · intro k hk
      simp only [hlo_def, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [hlo, rhoBlock_apply, if_pos hk]
      omega
  have khi : ∀ σ, ∑ k ∈ hi, rhoBlock Ψ N j (σ, k) ≤ ∑ k ∈ hi, b (σ, k) ∧
      ((∃ k ∈ hi, hi.card ≤ b (σ, k)) → ∑ k ∈ hi, rhoBlock Ψ N j (σ, k) < ∑ k ∈ hi, b (σ, k)) := by
    intro σ
    refine sum_le_of_injOn hi _ _ ?_ ?_ ?_
    · intro x hx y hy hxy
      simp only [hhi_def, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      exact hinj σ x y (iff_of_false hx hy) hxy
    · intro x hx y hy hxy
      simp only [hhi_def, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      exact rhoBlock_inj Ψ N j σ x y (iff_of_false hx hy) hxy
    · intro k hk
      simp only [hhi_def, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have := k.isLt
      rw [hhi, rhoBlock_apply, if_neg hk]
      omega
  have hlt' : ∑ p, rhoBlock Ψ N j p < ∑ p, b p := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_lt_sum (fun σ _ => ?_) ⟨τ, Finset.mem_univ _, ?_⟩
    · rw [split, split]
      have := (klo σ).1
      have := (khi σ).1
      omega
    · rw [split, split]
      by_cases h : (i : ℕ) < j
      · rw [if_pos h] at hlt
        have := (klo τ).2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, by rw [hlo]; exact hlt⟩
        have := (khi τ).1
        omega
      · rw [if_neg h] at hlt
        have := (khi τ).2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, by rw [hhi]; exact hlt⟩
        have := (klo τ).1
        omega
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum] at hdeg
  omega
end GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
