-- Prove2me | solution 1 for ConstructiveBundling.proposition_8
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:59:00.049673+00:00
-- url     : https://prove2.me/submissions/ab1e5eba-9987-4e1a-9750-b8ccbec115b5

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions

open ConstructiveBundling

variable {n : ℕ} {L H : ℝ} {f : ℝ → ℝ} {v : Bundle n → ℝ → ℝ}

private lemma mixV (a d : Bundle n → ℝ) (p q t : ℝ) :
    lotteryVirtualValue L H f v (p • a + q • d) t =
      p * lotteryVirtualValue L H f v a t + q * lotteryVirtualValue L H f v d t := by
  simp [lotteryVirtualValue, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

private lemma signMono : Monotone Real.sign := by
  intro x y h
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_neg hy]
    · norm_num
    · rw [Real.sign_of_pos hy]; norm_num
  · rcases h.eq_or_lt with rfl | hy
    · exact le_rfl
    · rw [Real.sign_of_pos hy]; norm_num
  · rw [Real.sign_of_pos hx, Real.sign_of_pos (hx.trans_le h)]

private lemma signLe {a b : ℝ} : Real.sign (a - b) ≤ 0 ↔ a ≤ b := by
  constructor
  · intro h
    by_contra! h'
    rw [Real.sign_of_pos (sub_pos.mpr h')] at h
    norm_num at h
  · intro h
    simpa using signMono (sub_nonpos.mpr h)

private lemma threshold (h : Assumption2 L H f v)
    (a d : Bundle n → ℝ) (ha : a ∈ stdSimplex ℝ (Bundle n)) (hd : d ∈ stdSimplex ℝ (Bundle n))
    (u w : Bundle n → ℝ) (hu : u ∈ stdSimplex ℝ (Bundle n)) (hw : w ∈ stdSimplex ℝ (Bundle n))
    (c : ℝ) (hc : c ≠ 0) (he : ∀ t ∈ typeSpace L H,
      lotteryVirtualValue L H f v u t - lotteryVirtualValue L H f v w t = c)
    (r : ℝ) : SingleCrossingOn (fun t =>
      lotteryVirtualValue L H f v a t - lotteryVirtualValue L H f v d t - r) (typeSpace L H) := by
  obtain ⟨x, y, hx, hy, k, hk, hxy⟩ : ∃ x y : Bundle n → ℝ,
      x ∈ stdSimplex ℝ (Bundle n) ∧ y ∈ stdSimplex ℝ (Bundle n) ∧
      ∃ k : ℝ, 0 ≤ k ∧ ∀ t ∈ typeSpace L H, k *
        (lotteryVirtualValue L H f v x t - lotteryVirtualValue L H f v y t) = r := by
    rcases le_total 0 (r / c) with hr | hr
    · refine ⟨u, w, hu, hw, r / c, hr, fun t ht => ?_⟩
      rw [he t ht, div_mul_cancel₀ _ hc]
    · refine ⟨w, u, hw, hu, -(r / c), neg_nonneg.mpr hr, fun t ht => ?_⟩
      rw [← neg_sub, neg_mul_neg, he t ht, div_mul_cancel₀ _ hc]
  let p := 1 / (1 + k)
  have hp : 0 < p := by unfold p; positivity
  have hsum : p + p * k = 1 := by
    unfold p
    field_simp <;> ring
  have hs := h _ (convex_stdSimplex ℝ _ ha hy hp.le (mul_nonneg hp.le hk) hsum)
    _ (convex_stdSimplex ℝ _ hd hx hp.le (mul_nonneg hp.le hk) hsum)
  have eq : ∀ t ∈ typeSpace L H,
      Real.sign (lotteryVirtualValue L H f v (p • a + (p * k) • y) t -
        lotteryVirtualValue L H f v (p • d + (p * k) • x) t) =
      Real.sign (lotteryVirtualValue L H f v a t - lotteryVirtualValue L H f v d t - r) := by
    intro t ht
    rw [mixV, mixV, ← hxy t ht]
    rw [show ∀ A D X Y : ℝ, p * A + p * k * Y - (p * D + p * k * X) =
        p * (A - D - k * (X - Y)) from by intros; ring]
    apply (show ∀ z : ℝ, Real.sign (p * z) = Real.sign z from ?_)
    intro z
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hp hz), Real.sign_of_neg hz]
    · simp
    · rw [Real.sign_of_pos (mul_pos hp hz), Real.sign_of_pos hz]
  rcases hs with hs | hs
  · left
    intro s hs' t ht hst
    dsimp only
    rw [← eq s hs', ← eq t ht]
    exact hs hs' ht hst
  · right
    intro s hs' t ht hst
    dsimp only
    rw [← eq s hs', ← eq t ht]
    exact hs hs' ht hst

private lemma monoThreshold {g : ℝ → ℝ}
    (h : ∀ r, SingleCrossingOn (fun t => g t - r) (typeSpace L H))
    (hle : g L ≤ g H) : MonotoneOn g (typeSpace L H) := by
  intro s hs t ht hst
  have hl : L ∈ typeSpace L H := Set.left_mem_Icc.mpr (hs.1.trans hs.2)
  have hh : H ∈ typeSpace L H := Set.right_mem_Icc.mpr (hs.1.trans hs.2)
  have hp : 0 ≤ Real.sign (g t - g L) := by
    rcases h (g L) with h' | h'
    · simpa using h' hl ht ht.1
    · exact le_trans (by simpa using signMono (sub_nonneg.mpr hle)) (h' ht hh ht.2)
  have hlt : g L ≤ g t := by
    by_contra! hn
    rw [Real.sign_of_neg (sub_neg.mpr hn)] at hp
    norm_num at hp
  apply signLe.mp
  rcases h (g t) with h' | h'
  · simpa using h' hs ht hst
  · exact le_trans (h' hl hs hs.1) (signLe.mpr hlt)

theorem solution {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA2 : Assumption2 tlo thi f v)
    (h : ∃ a0 ∈ stdSimplex ℝ (Bundle n), ∃ a0' ∈ stdSimplex ℝ (Bundle n), ∃ c : ℝ, c ≠ 0 ∧
      ∀ t ∈ (typeSpace tlo thi), lotteryVirtualValue tlo thi f v a0 t - lotteryVirtualValue tlo thi f v a0' t = c) :
    Assumption3 tlo thi f v := by
  obtain ⟨u, hu, w, hw, c, hc, he⟩ := h
  intro a ha d hd
  rcases le_total (lotteryVirtualValue tlo thi f v a tlo - lotteryVirtualValue tlo thi f v d tlo)
      (lotteryVirtualValue tlo thi f v a thi - lotteryVirtualValue tlo thi f v d thi) with hle | hle
  · exact Or.inl (monoThreshold (threshold hA2 a d ha hd u w hu hw c hc he) hle)
  · have h' := monoThreshold (g := fun t => lotteryVirtualValue tlo thi f v d t -
        lotteryVirtualValue tlo thi f v a t) (threshold hA2 d a hd ha u w hu hw c hc he) (by linarith)
    right
    intro s hs t ht hst
    dsimp
    have hh := h' hs ht hst
    dsimp at hh
    linarith
