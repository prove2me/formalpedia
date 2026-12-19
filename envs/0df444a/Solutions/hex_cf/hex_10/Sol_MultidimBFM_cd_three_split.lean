-- Prove2me | solution 1 for MultidimBFM.cd_three_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:13:50.441829+00:00
-- url     : https://prove2.me/submissions/5fdc3cf4-058c-4853-bc24-e3f323c2b823

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs

open Finset MultidimBFM

namespace CD3Aux

theorem tc_nonneg {n k : ℕ} (owner : Fin n → Fin k) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (S : Finset (Fin n)) : 0 ≤ totalCost owner c S := by
  unfold totalCost
  refine Finset.sum_nonneg fun i _ => ?_
  have h := (hc i).2.2 ∅ (S ∩ G owner i) (Finset.empty_subset _)
  rw [(hc i).2.1] at h; exact h

theorem tc_empty {n k : ℕ} (owner : Fin n → Fin k) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) : totalCost owner c ∅ = 0 := by
  unfold totalCost
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.empty_inter]; exact (hc i).2.1

theorem tc_super {n k : ℕ} (owner : Fin n → Fin k) (c : Profile n k)
    (hsup : ∀ i, IsSuperadditive (c i)) (S T : Finset (Fin n)) (hST : Disjoint S T) :
    totalCost owner c S + totalCost owner c T ≤ totalCost owner c (S ∪ T) := by
  unfold totalCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.union_inter_distrib_right]
  exact hsup i _ _ (Finset.disjoint_of_subset_left Finset.inter_subset_left
    (Finset.disjoint_of_subset_right Finset.inter_subset_left hST))

end CD3Aux

open CD3Aux in
theorem solution {n k : ℕ} (owner : Fin n → Fin k) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (hsup : ∀ i, IsSuperadditive (c i))
    (v : Finset (Fin n) → ℝ) (hxos : CompDesignBFM.IsXOS v) (hmono : IsMonotone v)
    (B κ Val : ℝ) (hB : 0 ≤ B) (hκ : 0 < κ) (A S : Finset (Fin n))
    (hA : ∀ e ∈ A, totalCost owner c {e} ≤ B)
    (hS : IsCDemandMax owner v c A κ Val S) (hVal : vStar owner v B c A ≤ Val) :
    ∃ T ⊆ S, totalCost owner c T ≤ B ∧
      (vStar owner v B c A - κ * B ≤ v T ∨ κ * B < 2 * v T) := by
  classical
  obtain ⟨hSA, hSv, hSmax⟩ := hS
  by_cases hfe : totalCost owner c S ≤ B
  · refine ⟨S, subset_refl _, hfe, Or.inl ?_⟩
    -- an optimal feasible set is a candidate of the constrained demand problem
    have hne : (A.powerset.filter (fun T => totalCost owner c T ≤ B)).Nonempty :=
      ⟨∅, by simp [tc_empty owner c hc, hB]⟩
    have hmax : ∃ O ∈ A.powerset.filter (fun T => totalCost owner c T ≤ B),
        v O = fmax (A.powerset.filter (fun T => totalCost owner c T ≤ B)) v := by
      unfold fmax; rw [dif_pos hne]
      obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_sup' hne v
      exact ⟨a, ha, h.symm⟩
    obtain ⟨O, hO, hOv⟩ := hmax
    rw [Finset.mem_filter, Finset.mem_powerset] at hO
    have hvs : vStar owner v B c A = v O := by unfold vStar; exact hOv.symm
    have h1 := hSmax O hO.1 (by rw [← hvs]; exact hVal)
    have h2 := tc_nonneg owner c hc S
    rw [hvs]
    nlinarith [hO.2]
  · push_neg at hfe
    -- a maximal feasible subset `X` of `S`
    set F := S.powerset.filter (fun T => totalCost owner c T ≤ B) with hF
    have hFne : F.Nonempty := ⟨∅, by simp [hF, tc_empty owner c hc, hB]⟩
    obtain ⟨X, hX, hXmax⟩ := Finset.exists_max_image F Finset.card hFne
    rw [hF, Finset.mem_filter, Finset.mem_powerset] at hX
    have hXS : X ≠ S := by rintro rfl; linarith [hX.2]
    obtain ⟨e, heS, heX⟩ : ∃ e ∈ S, e ∉ X := by
      by_contra h; push_neg at h
      exact hXS (Finset.Subset.antisymm hX.1 h)
    set Y := insert e X with hY
    have hYS : Y ⊆ S := Finset.insert_subset heS hX.1
    have hYc : B < totalCost owner c Y := by
      by_contra h; push_neg at h
      have := hXmax Y (by rw [hF, Finset.mem_filter, Finset.mem_powerset]; exact ⟨hYS, h⟩)
      rw [hY, Finset.card_insert_of_notMem heX] at this; omega
    -- the XOS clause supporting `S`
    obtain ⟨I, hI⟩ := hxos
    obtain ⟨⟨a, haI, haS⟩, -⟩ := hI S
    have hle : ∀ Z, ∑ i ∈ Z, a i ≤ v Z := fun Z => (hI Z).2 ⟨a, haI, rfl⟩
    -- marginal property of the argmax
    have hSY : S \ Y ⊆ A := Finset.sdiff_subset.trans hSA
    have hc1 := hSmax (S \ Y) hSY ((hmono _ _ Finset.sdiff_subset).trans hSv)
    have hsplit : totalCost owner c Y + totalCost owner c (S \ Y) ≤ totalCost owner c S := by
      have := tc_super owner c hsup Y (S \ Y) Finset.disjoint_sdiff
      rwa [Finset.union_sdiff_of_subset hYS] at this
    have hsum : ∑ i ∈ S, a i = ∑ i ∈ Y, a i + ∑ i ∈ S \ Y, a i := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hYS]
    have hYa : ∑ i ∈ Y, a i = ∑ i ∈ X, a i + a e := by
      rw [hY, Finset.sum_insert heX]; ring
    have hkey : κ * totalCost owner c Y ≤ ∑ i ∈ Y, a i := by
      have := hle (S \ Y); nlinarith
    have hXv := hle X
    have hev : a e ≤ v {e} := by have := hle {e}; simpa using this
    have hκB : κ * B < κ * totalCost owner c Y := mul_lt_mul_of_pos_left hYc hκ
    by_cases hXbig : κ * B < 2 * v X
    · exact ⟨X, hX.1, hX.2, Or.inr hXbig⟩
    · refine ⟨{e}, Finset.singleton_subset_iff.mpr heS, hA e (hSA heS), Or.inr ?_⟩
      push_neg at hXbig
      linarith
