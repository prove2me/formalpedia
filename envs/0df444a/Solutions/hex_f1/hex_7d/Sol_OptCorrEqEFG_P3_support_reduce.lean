-- Prove2me | solution 1 for OptCorrEqEFG.P3.support_reduce
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:02:38.408868+00:00
-- url     : https://prove2.me/submissions/21232bcd-1e95-466a-9864-1222c33a0e93

import Mathlib

set_option autoImplicit false

theorem solution {S C : Type} [Fintype S] [DecidableEq S] [Fintype C] (A : C → S → ℝ)
    (μ : S → ℝ) (h0 : ∀ σ, 0 ≤ μ σ) (h1 : ∑ σ, μ σ = 1) :
    ∃ μ' : S → ℝ, (∀ σ, 0 ≤ μ' σ) ∧ ∑ σ, μ' σ = 1 ∧
      (Finset.univ.filter fun σ => μ' σ ≠ 0).card ≤ Fintype.card C + 1 ∧
      ∀ c, ∑ σ, μ' σ * A c σ = ∑ σ, μ σ * A c σ := by
  classical
  let F : S → (C → ℝ) := fun σ c => A c σ
  let x : C → ℝ := ∑ σ, μ σ • F σ
  have hx : x ∈ convexHull ℝ (Set.range F) :=
    (convex_convexHull ℝ _).sum_mem (fun σ _ => h0 σ) h1
      (fun σ _ => subset_convexHull ℝ _ (Set.mem_range_self σ))
  obtain ⟨ι, hι, z, w, hzs, hai, hw0, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hx
  choose s hs using fun i => hzs (Set.mem_range_self i)
  let μ' : S → ℝ := fun σ => ∑ i, if s i = σ then w i else 0
  refine ⟨μ', ?_, ?_, ?_, ?_⟩
  · intro σ
    exact Finset.sum_nonneg (fun i _ => by split_ifs <;> linarith [hw0 i])
  · simp only [μ']
    rw [Finset.sum_comm]
    simp [hw1]
  · have hsub : (Finset.univ.filter fun σ => μ' σ ≠ 0) ⊆ Finset.univ.image s := by
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      by_contra hne
      push Not at hne
      apply hσ
      exact Finset.sum_eq_zero (fun i _ => by simp [hne i])
    have hc := hai.card_le_finrank_succ
    have hc2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    rw [Module.finrank_fintype_fun_eq_card] at hc2
    replace hc : Fintype.card ι ≤ Fintype.card C + 1 := by omega
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simpa using hc))
  · intro c
    have h2 : ∑ σ, μ' σ * A c σ = ∑ i, w i * A c (s i) := by
      simp only [μ', Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [ite_mul]
    have h3 : (∑ i, w i • z i) c = x c := by rw [hwz]
    rw [h2]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x, F] at h3
    rw [← h3]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hs i]

