-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_cordon_floor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:55:48.473713+00:00
-- url     : https://prove2.me/submissions/61360e42-da78-4921-aacf-f7338869d5a0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_17.hex_8c.Thm_CarbonPricingTraffic_corollary_3_1

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible)
    (C : Set N.Path) [DecidablePred (· ∈ C)] :
    (∀ x ∈ N.feasible, ∑ i, (if ∀ p, (⟨i, p⟩ : N.Path) ∈ C then N.d i else 0) ≤
      N.G1 (fun ip => if ip ∈ C then 1 else 0) x) ∧
    (∃ x ∈ N.feasible, N.G1 (fun ip => if ip ∈ C then 1 else 0) x =
      ∑ i, (if ∀ p, (⟨i, p⟩ : N.Path) ∈ C then N.d i else 0)) ∧
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t → ∀ x ∈ N.WE1 τ (fun ip => if ip ∈ C then 1 else 0) t,
      N.G1 (fun ip => if ip ∈ C then 1 else 0) x =
        ∑ i, (if ∀ p, (⟨i, p⟩ : N.Path) ∈ C then N.d i else 0) := by
  classical
  set g : N.Path → ℝ := fun ip => if ip ∈ C then 1 else 0 with hg
  have hg0 : ∀ ip, 0 ≤ g ip := fun ip => by simp only [hg]; split_ifs <;> norm_num
  have hsplit : ∀ x : N.Flow, N.G1 g x = ∑ i, ∑ p, g ⟨i, p⟩ * x ⟨i, p⟩ := fun x => by
    unfold Inst.G1
    exact Fintype.sum_sigma _
  have hlow : ∀ x ∈ N.feasible, ∑ i, (if ∀ p, (⟨i, p⟩ : N.Path) ∈ C then N.d i else 0) ≤
      N.G1 g x := by
    intro x hx
    rw [hsplit]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · rw [← hx.2 i]
      refine Finset.sum_le_sum fun p _ => ?_
      simp [hg, h p]
    · exact Finset.sum_nonneg fun p _ => mul_nonneg (hg0 _) (hx.1 _)
  have hsel : ∀ i, ∃ q : N.P i, (∀ p, (⟨i, p⟩ : N.Path) ∈ C) ∨ (⟨i, q⟩ : N.Path) ∉ C := by
    intro i
    by_cases h : ∀ p, (⟨i, p⟩ : N.Path) ∈ C
    · exact ⟨Classical.arbitrary _, Or.inl h⟩
    · push_neg at h
      obtain ⟨q, hq⟩ := h
      exact ⟨q, Or.inr hq⟩
  choose sel hsel using hsel
  let w : N.Flow := fun ip => if ip.2 = sel ip.1 then N.d ip.1 else 0
  have hw : w ∈ N.feasible := by
    refine ⟨fun ip => ?_, fun i => ?_⟩
    · simp only [w]; split_ifs
      · exact (N.d_pos _).le
      · exact le_refl _
    · simp [w]
  have hwG : N.G1 g w = ∑ i, (if ∀ p, (⟨i, p⟩ : N.Path) ∈ C then N.d i else 0) := by
    rw [hsplit]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w]
    rw [Finset.sum_eq_single (sel i)]
    · simp only [if_true]
      by_cases h : ∀ p, (⟨i, p⟩ : N.Path) ∈ C
      · simp [hg, h, h (sel i)]
      · have : (⟨i, sel i⟩ : N.Path) ∉ C := (hsel i).resolve_left h
        simp [hg, h, this]
    · intro p _ hp
      simp [hp]
    · simp
  refine ⟨hlow, ⟨w, hw, hwG⟩, ?_⟩
  have hcor := (corollary_3_1 N τ hτ g hg0).2
  refine ⟨∑ i, |Inst.cor31Term τ g i| + 1, by positivity, fun t ht x hx => ?_⟩
  have hlt : ∀ i, Inst.cor31Term τ g i < t := by
    intro i
    have : |Inst.cor31Term τ g i| ≤ ∑ k, |Inst.cor31Term τ g k| :=
      Finset.single_le_sum (f := fun k => |Inst.cor31Term τ g k|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [le_abs_self (Inst.cor31Term τ g i)]
  have ht0 : 0 ≤ t := by
    have : 0 ≤ ∑ k, |Inst.cor31Term τ g k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have h1 := hcor t ht0 hlt x hx w hw
  have h2 := hlow x hx.1
  linarith
