-- Prove2me | solution 1 for AgnosticImitate.Reduction.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T05:30:37.376477+00:00
-- url     : https://prove2.me/submissions/afeeb3d0-7edf-44f5-8b6a-097598f8a57a

import Mathlib
import Definitions.hex_ba.hex_60.Def_AgnosticImitate_Reduction_Losses

open AgnosticImitate.Reduction

theorem solution {A : Type*} (ℓ : ℝ → A → ℝ) (k : ℝ → A) (hk : IsBestResponse ℓ k)
    (T : ℕ) (w p : ℕ → ℝ) (hw : ∀ t ∈ Finset.Icc 1 T, 0 ≤ w t)
    (hp : ∀ t ∈ Finset.Icc 1 T, p t ∈ Set.Icc (-1 : ℝ) 1) (β : ℝ)
    (hβ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |discDeriv ℓ (k x) - discDeriv ℓ (k y)| ≤ β * |x - y|) :
    ∑ t ∈ Finset.Icc 1 T, prefixW w t * divergence ℓ (wavg w p t) (k (wavg w p (t - 1))) ≤
      2 * β * ∑ t ∈ Finset.Icc 1 T, w t ^ 2 / prefixW w t := by
  have hmem : ∀ t, t ≤ T → ∀ s ∈ Finset.Icc 1 t, s ∈ Finset.Icc 1 T := fun t ht s hs =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans ht⟩
  have hWdef : ∀ t, prefixW w t = ∑ s ∈ Finset.Icc 1 t, w s := fun t => rfl
  have hW0 : ∀ t, t ≤ T → 0 ≤ prefixW w t := fun t ht =>
    Finset.sum_nonneg (fun s hs => hw s (hmem t ht s hs))
  have hS : ∀ t, t ≤ T → prefixW w t * wavg w p t = ∑ s ∈ Finset.Icc 1 t, w s * p s := by
    intro t ht
    by_cases h0 : prefixW w t = 0
    · have hz : ∀ s ∈ Finset.Icc 1 t, w s = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun s hs => hw s (hmem t ht s hs))).mp h0
      rw [h0, zero_mul, Finset.sum_eq_zero (fun s hs => by rw [hz s hs, zero_mul])]
    · unfold wavg
      field_simp
  have hc : ∀ t, t ≤ T → wavg w p t ∈ Set.Icc (-1 : ℝ) 1 := by
    intro t ht
    by_cases h0 : prefixW w t = 0
    · unfold wavg
      rw [h0, div_zero]
      constructor <;> norm_num
    · have hpos : 0 < prefixW w t := lt_of_le_of_ne (hW0 t ht) (Ne.symm h0)
      have hu : ∑ s ∈ Finset.Icc 1 t, w s * p s ≤ ∑ s ∈ Finset.Icc 1 t, w s :=
        Finset.sum_le_sum (fun s hs => by
          have h1 := (hp s (hmem t ht s hs)).2
          have h2 := hw s (hmem t ht s hs)
          nlinarith)
      have hl : -∑ s ∈ Finset.Icc 1 t, w s ≤ ∑ s ∈ Finset.Icc 1 t, w s * p s := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum (fun s hs => by
          have h1 := (hp s (hmem t ht s hs)).1
          have h2 := hw s (hmem t ht s hs)
          nlinarith)
      rw [← hWdef] at hu hl
      unfold wavg
      rw [Set.mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
      constructor <;> linarith
  have hent : ∀ q ∈ Set.Icc (-1 : ℝ) 1, entropy ℓ q = expLoss ℓ q (k q) := by
    intro q hq
    haveI : Nonempty A := ⟨k 0⟩
    unfold entropy
    exact le_antisymm
      (ciInf_le ⟨expLoss ℓ q (k q), by rintro _ ⟨a, rfl⟩; exact hk q hq a⟩ (k q))
      (le_ciInf (fun a => hk q hq a))
  have hβ0 : 0 ≤ β := by
    have h1 := hβ 1 (by norm_num) (-1) (by norm_num)
    have h0 := abs_nonneg (discDeriv ℓ (k 1) - discDeriv ℓ (k (-1)))
    rw [show |(1 : ℝ) - (-1)| = 2 by norm_num] at h1
    linarith
  have hg : ∀ (q : ℝ) (a : A),
      expLoss ℓ q a = (ℓ 1 a + ℓ (-1) a) / 2 + q * discDeriv ℓ a := by
    intro q a
    unfold expLoss discDeriv
    ring
  have hsup : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      expLoss ℓ x (k x) ≤ expLoss ℓ y (k y) + discDeriv ℓ (k y) * (x - y) := by
    intro x hx y hy
    have h1 := hk x hx (k y)
    rw [hg x (k y)] at h1
    rw [hg y (k y)]
    linarith
  have breg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      divergence ℓ x (k y) ≤ β / 2 * (x - y) ^ 2 := by
    intro x hx y hy
    have hD : divergence ℓ x (k y) =
        expLoss ℓ y (k y) + discDeriv ℓ (k y) * (x - y) - expLoss ℓ x (k x) := by
      unfold divergence
      rw [hent x hx, hg x (k y), hg y (k y)]
      ring
    have hn : ∀ n : ℕ, 1 ≤ n →
        divergence ℓ x (k y) ≤ β / 2 * (x - y) ^ 2 * (1 + 1 / (n : ℝ)) := by
      intro n hn1
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
      obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (x - y) / n := ⟨_, rfl⟩
      have hzI : ∀ m : ℕ, m ≤ n → y + (m : ℝ) * δ ∈ Set.Icc (-1 : ℝ) 1 := by
        intro m hm
        have hθ0 : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
        have hθ1 : (m : ℝ) / n ≤ 1 := by
          rw [div_le_one hnpos]
          exact_mod_cast hm
        have hz : y + (m : ℝ) * δ = y + (m : ℝ) / n * (x - y) := by
          rw [hδ]
          ring
        rw [hz]
        obtain ⟨hx1, hx2⟩ := hx
        obtain ⟨hy1, hy2⟩ := hy
        constructor
        · nlinarith [mul_nonneg hθ0 (by linarith : (0 : ℝ) ≤ x + 1),
            mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (m : ℝ) / n) (by linarith : (0 : ℝ) ≤ y + 1)]
        · nlinarith [mul_nonneg hθ0 (by linarith : (0 : ℝ) ≤ 1 - x),
            mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (m : ℝ) / n) (by linarith : (0 : ℝ) ≤ 1 - y)]
      have hind : ∀ m : ℕ, m ≤ n →
          expLoss ℓ y (k y) - expLoss ℓ (y + (m : ℝ) * δ) (k (y + (m : ℝ) * δ)) ≤
            -((m : ℝ) * δ * discDeriv ℓ (k y)) + β * δ ^ 2 * ((m : ℝ) * ((m : ℝ) + 1) / 2) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have ih' := ih (by omega)
          have hz1 := hzI (m + 1) hm
          have hz0 := hzI m (by omega)
          have hs := hsup _ hz0 _ hz1
          have hl := hβ _ hz1 y hy
          push_cast at hz1 hs hl ⊢
          obtain ⟨G, hG⟩ : ∃ G : ℝ, G =
              discDeriv ℓ (k (y + ((m : ℝ) + 1) * δ)) - discDeriv ℓ (k y) := ⟨_, rfl⟩
          rw [← hG] at hl
          have ha : |y + ((m : ℝ) + 1) * δ - y| = ((m : ℝ) + 1) * |δ| := by
            rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity)]
          rw [ha] at hl
          have h1 : -(δ * G) ≤ |δ| * |G| := by
            rw [← abs_mul]
            exact neg_le_abs _
          have h2 : |δ| * |G| ≤ |δ| * (β * (((m : ℝ) + 1) * |δ|)) :=
            mul_le_mul_of_nonneg_left hl (abs_nonneg δ)
          have h3 : |δ| * (β * (((m : ℝ) + 1) * |δ|)) = β * ((m : ℝ) + 1) * δ ^ 2 := by
            rw [show |δ| * (β * (((m : ℝ) + 1) * |δ|)) = β * ((m : ℝ) + 1) * (|δ| * |δ|) by ring,
              abs_mul_abs_self]
            ring
          have hGδ : δ * G = δ * discDeriv ℓ (k (y + ((m : ℝ) + 1) * δ)) -
              δ * discDeriv ℓ (k y) := by
            rw [hG]
            ring
          linarith
      have hfin := hind n le_rfl
      have hnδ : (n : ℝ) * δ = x - y := by
        rw [hδ]
        field_simp
      have hxe : y + (n : ℝ) * δ = x := by
        rw [hnδ]
        ring
      rw [hxe] at hfin
      rw [hD]
      have e1 : (n : ℝ) * δ * discDeriv ℓ (k y) = discDeriv ℓ (k y) * (x - y) := by
        rw [hnδ]
        ring
      have e2 : β * δ ^ 2 * ((n : ℝ) * ((n : ℝ) + 1) / 2) =
          β / 2 * (x - y) ^ 2 * (1 + 1 / (n : ℝ)) := by
        rw [hδ]
        field_simp <;> ring
      linarith
    by_contra hcon
    push_neg at hcon
    obtain ⟨c, hc'⟩ : ∃ c : ℝ, c = β / 2 * (x - y) ^ 2 := ⟨_, rfl⟩
    rw [← hc'] at hcon
    have hc0 : 0 ≤ c := by
      rw [hc']
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have hgap : 0 < divergence ℓ x (k y) - c := by linarith
    obtain ⟨n, hn'⟩ := exists_nat_gt (c / (divergence ℓ x (k y) - c))
    have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hc0 hgap.le) hn'
    have hn1 : 1 ≤ n := by exact_mod_cast hnpos
    have h := hn n hn1
    rw [← hc'] at h
    rw [div_lt_iff₀ hgap] at hn'
    have h4 : c * (1 + 1 / (n : ℝ)) = c + c / n := by ring
    have h5 : c / n < divergence ℓ x (k y) - c := by
      rw [div_lt_iff₀ hnpos]
      linarith
    linarith
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  by_cases h0 : prefixW w (s + 1) = 0
  · rw [h0, zero_mul, div_zero, mul_zero]
  · have hpos := lt_of_le_of_ne (hW0 _ htT) (Ne.symm h0)
    have hx := hc (s + 1) htT
    have hy := hc s (by omega)
    have hb := breg _ hx _ hy
    have hWs : prefixW w (s + 1) = prefixW w s + w (s + 1) := by
      rw [hWdef, hWdef, Finset.sum_Icc_succ_top (by omega)]
    have hSs : prefixW w (s + 1) * wavg w p (s + 1) =
        prefixW w s * wavg w p s + w (s + 1) * p (s + 1) := by
      rw [hS (s + 1) htT, hS s (by omega), Finset.sum_Icc_succ_top (by omega)]
    have hΔ : prefixW w (s + 1) * (wavg w p (s + 1) - wavg w p s) =
        w (s + 1) * (p (s + 1) - wavg w p s) := by
      rw [mul_sub, hSs, hWs]
      ring
    have hpt := hp (s + 1) ht
    have habs : (p (s + 1) - wavg w p s) ^ 2 ≤ 4 := by
      obtain ⟨a1, a2⟩ := hpt
      obtain ⟨b1, b2⟩ := hy
      nlinarith
    have h1 : prefixW w (s + 1) * divergence ℓ (wavg w p (s + 1)) (k (wavg w p s)) ≤
        prefixW w (s + 1) * (β / 2 * (wavg w p (s + 1) - wavg w p s) ^ 2) :=
      mul_le_mul_of_nonneg_left hb hpos.le
    have h2 : prefixW w (s + 1) * (β / 2 * (wavg w p (s + 1) - wavg w p s) ^ 2) =
        β / 2 * (w (s + 1) * (p (s + 1) - wavg w p s)) ^ 2 / prefixW w (s + 1) := by
      rw [← hΔ]
      field_simp <;> ring
    have h3 : β / 2 * (w (s + 1) * (p (s + 1) - wavg w p s)) ^ 2 / prefixW w (s + 1) ≤
        2 * β * (w (s + 1) ^ 2 / prefixW w (s + 1)) := by
      rw [show 2 * β * (w (s + 1) ^ 2 / prefixW w (s + 1)) =
        (2 * β * w (s + 1) ^ 2) / prefixW w (s + 1) by ring]
      apply div_le_div_of_nonneg_right _ hpos.le
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left habs (mul_nonneg hβ0 (sq_nonneg (w (s + 1))))]
    linarith
