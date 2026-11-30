-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mr_one_error_le_ranking_loss
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:20:16.352153+00:00
-- url     : https://prove2.me/submissions/69380f09-e32d-4af8-a5a2-555db3fc6d7b

import Mathlib

open Finset in
theorem solution (k m : ℕ) (D : Fin m → ℝ) (hD : ∀ i, 0 ≤ D i) (f : Fin m → Fin k → ℝ)
    (Y : Fin m → Finset (Fin k)) (hY : ∀ i, (Y i).Nonempty) (hYc : ∀ i, Y i ≠ univ)
    (H1 : Fin m → Fin k) (hH1 : ∀ i ℓ, f i ℓ ≤ f i (H1 i)) :
    ∑ i, D i * (if H1 i ∈ Y i then 0 else 1) ≤
      ((k : ℝ) - 1) * ∑ i, D i *
        ((((univ \ Y i) ×ˢ Y i).filter (fun p => f i p.2 ≤ f i p.1)).card /
          (((Y i).card : ℝ) * ((univ \ Y i).card : ℝ))) := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs with hmem
  · simp only [mul_zero]
    have hk : (1:ℝ) ≤ k := by
      obtain ⟨ℓ, _⟩ := hY i
      have : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact ℓ.elim0)
      exact_mod_cast this
    have : 0 ≤ D i * ((((univ \ Y i) ×ˢ Y i).filter (fun p => f i p.2 ≤ f i p.1)).card /
          (((Y i).card : ℝ) * ((univ \ Y i).card : ℝ))) := mul_nonneg (hD i) (by positivity)
    nlinarith
  · have hc : H1 i ∈ univ \ Y i := by simp [hmem]
    set a := (Y i).card with ha
    set c := (univ \ Y i).card with hc'
    have ha1 : 1 ≤ a := (hY i).card_pos
    have hc1 : 1 ≤ c := ⟨H1 i, hc⟩ |> Finset.Nonempty.card_pos
    have hck : c + 1 ≤ k := by
      have h1 : c + a = k := by
        rw [hc', ha, card_sdiff_of_subset (subset_univ _)]
        simp only [card_univ, Fintype.card_fin]
        have : (Y i).card ≤ k := by
          calc (Y i).card ≤ (univ : Finset (Fin k)).card := card_le_card (subset_univ _)
            _ = k := by simp
        omega
      omega
    -- many misordered pairs
    have hpairs : a ≤ (((univ \ Y i) ×ˢ Y i).filter (fun p => f i p.2 ≤ f i p.1)).card := by
      have hsub : (Y i).map ⟨fun l => (H1 i, l), fun x y h => by simpa using h⟩ ⊆
          ((univ \ Y i) ×ˢ Y i).filter (fun p => f i p.2 ≤ f i p.1) := by
        intro p hp
        simp only [mem_map] at hp
        obtain ⟨l, hl, rfl⟩ := hp
        simp only [mem_filter, mem_product]
        exact ⟨⟨hc, hl⟩, hH1 i l⟩
      have h2 := card_le_card hsub
      rw [card_map] at h2
      exact h2
    have haR : (1:ℝ) ≤ a := by exact_mod_cast ha1
    have hcR : (1:ℝ) ≤ c := by exact_mod_cast hc1
    have hckR : (c:ℝ) + 1 ≤ k := by exact_mod_cast hck
    have hpR : (a:ℝ) ≤ (((univ \ Y i) ×ˢ Y i).filter (fun p => f i p.2 ≤ f i p.1)).card := by
      exact_mod_cast hpairs
    set P : ℝ := ((((univ \ Y i) ×ˢ Y i).filter (fun p => f i p.2 ≤ f i p.1)).card : ℝ) with hP
    have hratio : 1 ≤ ((k:ℝ) - 1) * (P / ((a:ℝ) * (c:ℝ))) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith
    calc D i * 1 = D i * 1 := rfl
      _ ≤ D i * (((k:ℝ) - 1) * (P / ((a:ℝ) * (c:ℝ)))) := mul_le_mul_of_nonneg_left hratio (hD i)
      _ = ((k:ℝ) - 1) * (D i * (P / ((a:ℝ) * (c:ℝ)))) := by ring
