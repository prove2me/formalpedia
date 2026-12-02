-- Prove2me | solution 1 for GroundTheory.BlockD.FourierDecayAlt.GaugeExists.natDegree_prod_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:13:23.826041+00:00
-- url     : https://prove2.me/submissions/156e0d64-4856-41d2-aeca-b258b98f5df9

import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Definitions.hex_c6.hex_99.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_RotationOfDiagonalGenerator
import Mathlib
import Mathlib.Tactic
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Polynomial Formalism.REAL
open GroundTheory GroundTheory.BlockD GroundTheory.BlockD.FourierDecayAlt GroundTheory.BlockD.FourierDecayAlt.GaugeExists
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A]
theorem _root_.solution {n : ℕ} (E : Fin n → Fin n → A) {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    (List.ofFn fun k : Fin n => tmPoly E k (σ k) k).prod.natDegree + 2 ≤ n  := by
  have hdeg : ∀ k : Fin n, (tmPoly E k (σ k) k).natDegree ≤ if σ k = k then 1 else 0 := by
    intro k
    unfold tmPoly
    by_cases h : σ k = k
    · simp only [h, if_true]
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      refine max_le (Polynomial.natDegree_X_sub_C_le _) ?_
      simp
    · simp only [h, if_false, zero_add]
      simp
  have hsum : (List.ofFn fun k : Fin n => tmPoly E k (σ k) k).prod.natDegree ≤ ∑ k : Fin n, (if σ k = k then 1 else 0) := by
    refine (Polynomial.natDegree_list_prod_le _).trans ?_
    rw [List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_le_sum (fun k _ => hdeg k)
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
    by_contra h
    push_neg at h
    exact hσ (Equiv.ext h)
  have hsx : σ (σ x) ≠ σ x := fun h => hx (σ.injective h)
  have hne : x ≠ σ x := fun h => hx h.symm
  have hcard : (∑ k : Fin n, (if σ k = k then 1 else 0)) + 2 ≤ n := by
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    have h1 : (Finset.univ.filter (fun k : Fin n => σ k = k)) ∪ {x, σ x} ⊆ Finset.univ := Finset.subset_univ _
    have h2 : Disjoint (Finset.univ.filter (fun k : Fin n => σ k = k)) {x, σ x} := by
      rw [Finset.disjoint_left]
      intro k hk hk2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hk hk2
      rcases hk2 with rfl | rfl
      · exact hx hk
      · exact hsx hk
    have h3 := Finset.card_le_card h1
    rw [Finset.card_union_of_disjoint h2, Finset.card_pair hne] at h3
    simpa using h3
  omega

