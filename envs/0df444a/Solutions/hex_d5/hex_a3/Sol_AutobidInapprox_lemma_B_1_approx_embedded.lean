-- Prove2me | solution 1 for AutobidInapprox.lemma_B_1_approx_embedded
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:11:24.813365+00:00
-- url     : https://prove2.me/submissions/8efac7af-0297-468b-a8f9-67b9dbf79aeb

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

theorem rbe_ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max 0).2 (Or.inl le_rfl)

theorem rbe_bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

theorem rbe_ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

theorem rbe_sum3 {S : Type} [Fintype S] (f : S → ℝ) (j₁ j₂ t : S) (h12 : j₁ ≠ j₂) (h1t : j₁ ≠ t)
    (h2t : j₂ ≠ t) (hrest : ∀ j, j ≠ j₁ → j ≠ j₂ → j ≠ t → f j = 0) :
    ∑ j, f j = f j₁ + f j₂ + f t := by
  rw [← Finset.sum_subset (Finset.subset_univ {j₁, j₂, t})]
  · rw [Finset.sum_insert (by simp [h12, h1t]), Finset.sum_insert (by simp [h2t]),
      Finset.sum_singleton]
    ring
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hrest j hj.1 hj.2.1 hj.2.2

theorem rbe_sum2 {N : Type} [Fintype N] (g : N → ℝ) (A B : N) (hAB : A ≠ B)
    (hrest : ∀ i, i ≠ A → i ≠ B → g i = 0) : ∑ i, g i = g A + g B := by
  rw [← Finset.sum_subset (Finset.subset_univ {A, B})]
  · rw [Finset.sum_pair hAB]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hrest i hi.1 hi.2

theorem rbe_sum_ge2 {S : Type} [Fintype S] (f : S → ℝ) (hnn : ∀ j, 0 ≤ f j) (j₂ t : S)
    (h2t : j₂ ≠ t) : f j₂ + f t ≤ ∑ j, f j := by
  rw [← Finset.sum_pair h2t]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hnn j)

theorem rbe_sum_le_single {S : Type} [Fintype S] (f : S → ℝ) (t : S) (h : ∀ j, j ≠ t → f j ≤ 0) :
    ∑ j, f j ≤ f t := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
  have : ∑ j ∈ Finset.univ.erase t, f j ≤ 0 :=
    Finset.sum_nonpos fun j hj => h j (Finset.ne_of_mem_erase hj)
  linarith

/-- The real-arithmetic core: from the per-bidder facts to the bounds. -/
theorem rbe_core (r β a b x01 x02 x11 x12 h01 h02 h11 h12 : ℝ) (hr : 0 < r) (hβ0 : 0 ≤ β)
    (hβ : β < 1 / 6) (ha : 1 ≤ a) (_hb : 1 ≤ b)
    (hx01 : 0 ≤ x01) (hx02 : 0 ≤ x02) (hx11 : 0 ≤ x11) (hx12 : 0 ≤ x12) (hx12u : x12 ≤ 1)
    (hs1 : x01 + x11 = 1)
    (g01 : b * r ≤ h01) (g02 : b * (r / 2) ≤ h02) (g11 : a * (2 * r) ≤ h11) (g12 : a * r ≤ h12)
    -- RoS of Autobidder 1 (items 2 and target; item 1 contributes 0 value and ≥ 0 payment)
    (ros1 : (1 - β) * (x01 * h01 + x02 * h02) ≤ x01 * (2 * r) + x02 * r)
    -- RoS of Autobidder 2 (item 1 is free)
    (ros2 : (1 - β) * (x11 * h11 + x12 * h12) ≤ r / 2 + x11 * r + x12 * (r / 2))
    -- near-top on item 2 for Autobidder 2 against Autobidder 1, if it wins some
    (top11 : 0 < x11 → (1 - β) * (a * (2 * r)) ≤ b * r)
    -- near-top on the target item for Autobidder 2 against Autobidder 1, if it wins some
    (top12 : 0 < x12 → (1 - β) * (a * r) ≤ b * (r / 2))
    -- maximal pacing of Autobidder 2 when it wins nothing of item 2
    (pace2 : x11 = 0 → r / 2 ≤ (1 + β) * (x12 * h12)) :
    (1 - β) ^ 2 * a ≤ 1 ∧ (1 - β) * b ≤ 2 := by
  have h1β : 0 < 1 - β := by linarith
  -- Autobidder 1 wins part of item 2
  have hx01pos : 0 < x01 := by
    by_contra hc
    have h0 : x01 = 0 := le_antisymm (not_lt.1 hc) hx01
    have h11' : x11 = 1 := by linarith
    rw [h11'] at ros2
    have k1 : (1 - β) * (x12 * (a * r)) ≤ (1 - β) * (x12 * h12) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g12 hx12) h1β.le
    have k2 : x12 * r ≤ x12 * (a * r) := by
      have : r ≤ a * r := by nlinarith
      exact mul_le_mul_of_nonneg_left this hx12
    have k3 : (1 - β) * (1 * (a * (2 * r))) ≤ (1 - β) * (1 * h11) :=
      mul_le_mul_of_nonneg_left (by linarith) h1β.le
    have k4 : 2 * r ≤ a * (2 * r) := by nlinarith
    have k5 : β * (x12 * r) ≤ β * r := mul_le_mul_of_nonneg_left (by nlinarith) hβ0
    have k6 : (1 - β) * (x12 * r) ≤ (1 - β) * (x12 * (a * r)) :=
      mul_le_mul_of_nonneg_left k2 h1β.le
    have k7 : (1 - β) * (2 * r) ≤ (1 - β) * (a * (2 * r)) := mul_le_mul_of_nonneg_left k4 h1β.le
    nlinarith
  -- (1 - β) b ≤ 2 from the RoS constraint of Autobidder 1
  have hb2 : (1 - β) * b ≤ 2 := by
    have k1 : x01 * (b * r) ≤ x01 * h01 := mul_le_mul_of_nonneg_left g01 hx01
    have k2 : x02 * (b * (r / 2)) ≤ x02 * h02 := mul_le_mul_of_nonneg_left g02 hx02
    have k3 := mul_le_mul_of_nonneg_left (add_le_add k1 k2) h1β.le
    set w := r * (2 * x01 + x02) with hw
    have hwpos : 0 < w := by rw [hw]; nlinarith
    have e : (1 - β) * (x01 * (b * r) + x02 * (b * (r / 2))) = (1 - β) * b * w / 2 := by
      rw [hw]; ring
    have e2 : x01 * (2 * r) + x02 * r = w := by rw [hw]; ring
    have : (1 - β) * b * w ≤ 2 * w := by linarith
    exact le_of_mul_le_mul_right this hwpos
  refine ⟨?_, hb2⟩
  have hsq : (1 - β) ^ 2 * a = (1 - β) * ((1 - β) * a) := by ring
  rcases lt_or_eq_of_le hx11 with hpos | hzero
  · have k := top11 hpos
    -- (1-β) a ≤ b/2
    have k' : (1 - β) * a * (2 * r) ≤ b * r := by linarith
    have hab : (1 - β) * a ≤ b / 2 := by
      have : (1 - β) * a * (2 * r) ≤ b / 2 * (2 * r) := by linarith
      exact le_of_mul_le_mul_right this (by linarith)
    have := mul_le_mul_of_nonneg_left hab h1β.le
    rw [hsq]; linarith
  · have hp := pace2 hzero.symm
    have hx12pos : 0 < x12 := by
      by_contra hc
      have h0 : x12 = 0 := le_antisymm (not_lt.1 hc) hx12
      rw [h0, zero_mul, mul_zero] at hp
      linarith
    have k := top12 hx12pos
    have hab : (1 - β) * a ≤ b / 2 := by
      have : (1 - β) * a * r ≤ b / 2 * r := by linarith
      exact le_of_mul_le_mul_right this hr
    have := mul_le_mul_of_nonneg_left hab h1β.le
    rw [hsq]; linarith

end AutobidInapprox

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (r β : ℝ) (A B : N) (j₁ j₂ t : S) (hAB : A ≠ B) (h12 : j₁ ≠ j₂) (h1t : j₁ ≠ t) (h2t : j₂ ≠ t)
    (vA1 : I.val A j₁ = 0) (vA2 : I.val A j₂ = 2 * r) (vAt : I.val A t = r)
    (vB1 : I.val B j₁ = r / 2) (vB2 : I.val B j₂ = r) (vBt : I.val B t = r / 2)
    (vA0 : ∀ j, j ≠ j₁ → j ≠ j₂ → j ≠ t → I.val A j = 0)
    (vB0 : ∀ j, j ≠ j₁ → j ≠ j₂ → j ≠ t → I.val B j = 0)
    (v1 : ∀ i, i ≠ A → i ≠ B → I.val i j₁ = 0) (v2 : ∀ i, i ≠ A → i ≠ B → I.val i j₂ = 0)
    (hr : 0 < r) (hβ0 : 0 ≤ β) (hβ : β < 1 / 6) (hM : 2 < (1 - β) * I.M)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    (1 - β) ^ 2 * m A ≤ 1 ∧ 2 * (1 - β) ≤ m B ∧ (1 - β) * m B ≤ 2 ∧
      r ≤ max (m A * r) (m B * (r / 2)) ∧ (1 - β) ^ 2 * max (m A * r) (m B * (r / 2)) ≤ r := by
  obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
  have bid : ∀ i j, I.bid m i j = m i * I.val i j := fun _ _ => rfl
  have ha := (hm A).1
  have hb := (hm B).1
  have h1β : 0 < 1 - β := by linarith
  have hBA : B ≠ A := Ne.symm hAB
  -- item j₁ goes to B
  have hv1 : ∀ i, i ≠ B → I.val i j₁ = 0 := by
    intro i hi
    by_cases hiA : i = A
    · rw [hiA]; exact vA1
    · exact v1 i hiA hi
  have hz1 : ∀ i, i ≠ B → x i j₁ = 0 := by
    intro i hi
    by_contra hne
    have hp := lt_of_le_of_ne (hx i j₁).1 (Ne.symm hne)
    have k := htop i j₁ hp B
    rw [bid, bid, vB1, hv1 i hi, mul_zero] at k
    have : 0 < (1 - β) * (m B * (r / 2)) := by
      apply mul_pos h1β; apply mul_pos (by linarith); linarith
    linarith
  have hxB1 : x B j₁ = 1 := by
    have := hsum j₁
    rw [Finset.sum_eq_single B (fun i _ hi => hz1 i hi) (by simp)] at this
    exact this
  -- item j₂ is shared by A and B only
  have hz2 : ∀ i, i ≠ A → i ≠ B → x i j₂ = 0 := by
    intro i hiA hiB
    by_contra hne
    have hp := lt_of_le_of_ne (hx i j₂).1 (Ne.symm hne)
    have k := htop i j₂ hp A
    rw [bid, bid, vA2, v2 i hiA hiB, mul_zero] at k
    have : 0 < (1 - β) * (m A * (2 * r)) := by
      apply mul_pos h1β; apply mul_pos (by linarith); linarith
    linarith
  have hs1 : x A j₂ + x B j₂ = 1 := by
    have := hsum j₂
    rw [rbe_sum2 (fun i => x i j₂) A B hAB hz2] at this
    exact this
  -- prices
  have g01 : m B * r ≤ I.highestOther m A j₂ := by
    have := rbe_bid_le_ho I m hBA j₂; rwa [bid, vB2] at this
  have g02 : m B * (r / 2) ≤ I.highestOther m A t := by
    have := rbe_bid_le_ho I m hBA t; rwa [bid, vBt] at this
  have g11 : m A * (2 * r) ≤ I.highestOther m B j₂ := by
    have := rbe_bid_le_ho I m hAB j₂; rwa [bid, vA2] at this
  have g12 : m A * r ≤ I.highestOther m B t := by
    have := rbe_bid_le_ho I m hAB t; rwa [bid, vAt] at this
  have h10 : I.highestOther m B j₁ ≤ 0 := by
    apply rbe_ho_le I m B j₁ le_rfl
    intro i hi; rw [bid, hv1 i hi, mul_zero]
  -- RoS of A
  have ros1 : (1 - β) * (x A j₂ * I.highestOther m A j₂ + x A t * I.highestOther m A t) ≤
      x A j₂ * (2 * r) + x A t * r := by
    have k := hros A
    rw [rbe_sum3 (fun j => x A j * I.val A j) j₁ j₂ t h12 h1t h2t
      (fun j a b c => by rw [vA0 j a b c, mul_zero]), vA1, vA2, vAt] at k
    have hge := rbe_sum_ge2 (fun j => x A j * I.highestOther m A j)
      (fun j => mul_nonneg (hx A j).1 (rbe_ho_nonneg I m A j)) j₂ t h2t
    have := mul_le_mul_of_nonneg_left hge h1β.le
    linarith
  -- RoS of B
  have ros2 : (1 - β) * (x B j₂ * I.highestOther m B j₂ + x B t * I.highestOther m B t) ≤
      r / 2 + x B j₂ * r + x B t * (r / 2) := by
    have k := hros B
    rw [rbe_sum3 (fun j => x B j * I.val B j) j₁ j₂ t h12 h1t h2t
      (fun j a b c => by rw [vB0 j a b c, mul_zero]), vB1, vB2, vBt, hxB1] at k
    have hge := rbe_sum_ge2 (fun j => x B j * I.highestOther m B j)
      (fun j => mul_nonneg (hx B j).1 (rbe_ho_nonneg I m B j)) j₂ t h2t
    have := mul_le_mul_of_nonneg_left hge h1β.le
    linarith
  have top11 : 0 < x B j₂ → (1 - β) * (m A * (2 * r)) ≤ m B * r := by
    intro hp; have k := htop B j₂ hp A; rwa [bid, bid, vA2, vB2] at k
  have top12 : 0 < x B t → (1 - β) * (m A * r) ≤ m B * (r / 2) := by
    intro hp; have k := htop B t hp A; rwa [bid, bid, vAt, vBt] at k
  have hcore := fun (pace2 : x B j₂ = 0 → r / 2 ≤ (1 + β) * (x B t * I.highestOther m B t)) =>
    rbe_core r β (m A) (m B) (x A j₂) (x A t) (x B j₂) (x B t) _ _ _ _ hr hβ0 hβ ha hb
      (hx A j₂).1 (hx A t).1 (hx B j₂).1 (hx B t).1 (hx B t).2 hs1 g01 g02 g11 g12 ros1 ros2
      top11 top12 pace2
  have hb2 : (1 - β) * m B ≤ 2 := by
    by_cases hz : x B j₂ = 0
    · have hxA2 : x A j₂ = 1 := by linarith
      rw [hxA2] at ros1
      have k1 : 1 * (m B * r) ≤ 1 * I.highestOther m A j₂ := by linarith
      have k2 : x A t * (m B * (r / 2)) ≤ x A t * I.highestOther m A t :=
        mul_le_mul_of_nonneg_left g02 (hx A t).1
      have k3 := mul_le_mul_of_nonneg_left (add_le_add k1 k2) h1β.le
      set w := r * (2 + x A t) with hw
      have hwpos : 0 < w := by rw [hw]; nlinarith [(hx A t).1]
      have e : (1 - β) * (1 * (m B * r) + x A t * (m B * (r / 2))) = (1 - β) * m B * w / 2 := by
        rw [hw]; ring
      have e2 : 1 * (2 * r) + x A t * r = w := by rw [hw]; ring
      have : (1 - β) * m B * w ≤ 2 * w := by linarith
      exact le_of_mul_le_mul_right this hwpos
    · exact (hcore (fun h => absurd h hz)).2
  have hmBM : m B ≠ I.M := by
    intro he; rw [he] at hb2; linarith
  -- B wins nothing it does not value except at price ≤ 0
  have hBrest : ∀ j, j ≠ t → x B j ≠ 0 → j ≠ j₁ → j ≠ j₂ → I.highestOther m B j ≤ 0 := by
    intro j _ hxj hj1 hj2
    have hp := lt_of_le_of_ne (hx B j).1 (Ne.symm hxj)
    apply rbe_ho_le I m B j le_rfl
    intro i' _
    have k := htop B j hp i'
    rw [bid, bid, vB0 j hj1 hj2 (by assumption), mul_zero] at k
    have := (div_le_iff₀ h1β).2 (by linarith : (1 - β) * (m i' * I.val i' j) ≤ 0 * (1 - β))
    rw [bid]; nlinarith
  have pace2 : x B j₂ = 0 → r / 2 ≤ (1 + β) * (x B t * I.highestOther m B t) := by
    intro hz
    have k := hpace B hmBM
    rw [rbe_sum3 (fun j => x B j * I.val B j) j₁ j₂ t h12 h1t h2t
      (fun j a b c => by rw [vB0 j a b c, mul_zero]), vB1, vB2, vBt, hxB1, hz] at k
    have hle : ∑ j, x B j * I.highestOther m B j ≤ x B t * I.highestOther m B t := by
      apply rbe_sum_le_single (fun j => x B j * I.highestOther m B j) t
      intro j hjt
      by_cases hj1 : j = j₁
      · rw [hj1]; exact mul_nonpos_of_nonneg_of_nonpos (hx B j₁).1 h10
      by_cases hj2 : j = j₂
      · rw [hj2, hz, zero_mul]
      by_cases hxj : x B j = 0
      · rw [hxj, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (hx B j).1 (hBrest j hjt hxj hj1 hj2)
    have := mul_le_mul_of_nonneg_left hle (by linarith : (0:ℝ) ≤ 1 + β)
    have : 0 ≤ x B t * (r / 2) := mul_nonneg (hx B t).1 (by linarith)
    linarith
  obtain ⟨hA, hB⟩ := hcore pace2
  -- lower bound on m_B
  have hlow : 2 * (1 - β) ≤ m B := by
    rcases lt_or_eq_of_le (hx B j₂).1 with hpos | hzero
    · have k := top11 hpos
      have k1 : (1 - β) * (2 * r) ≤ (1 - β) * (m A * (2 * r)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) h1β.le
      have : 2 * (1 - β) * r ≤ m B * r := by linarith
      exact le_of_mul_le_mul_right this hr
    · have hp := pace2 hzero.symm
      have hxt : 0 < x B t := by
        by_contra hc
        have h0 : x B t = 0 := le_antisymm (not_lt.1 hc) (hx B t).1
        rw [h0, zero_mul, mul_zero] at hp
        linarith
      have k := top12 hxt
      have k1 : (1 - β) * r ≤ (1 - β) * (m A * r) :=
        mul_le_mul_of_nonneg_left (by nlinarith) h1β.le
      have : 2 * (1 - β) * r ≤ m B * r := by linarith
      exact le_of_mul_le_mul_right this hr
  refine ⟨hA, hlow, hB, le_max_of_le_left (by nlinarith), ?_⟩
  rw [mul_max_of_nonneg _ _ (by positivity)]
  apply max_le
  · have := mul_le_mul_of_nonneg_right hA hr.le; linarith
  · have hq : (1 - β) ^ 2 * (m B * (r / 2)) = (1 - β) * ((1 - β) * m B) * (r / 2) := by ring
    rw [hq]
    have k1 : (1 - β) * ((1 - β) * m B) ≤ (1 - β) * 2 := mul_le_mul_of_nonneg_left hB h1β.le
    have k2 := mul_le_mul_of_nonneg_right k1 (by linarith : (0:ℝ) ≤ r / 2)
    have k3 : 0 ≤ β * r := mul_nonneg hβ0 hr.le
    have e : (1 - β) * 2 * (r / 2) = r - β * r := by ring
    linarith
