-- Prove2me | solution 1 for SoftmaxAttnFD.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T02:44:46.371846+00:00
-- url     : https://prove2.me/submissions/a502e6db-3921-4ae0-9d1b-5aaaa8e0003a

import Definitions.hex_08.hex_3c.Def_SoftmaxAttnFD_softmax

open SoftmaxAttnFD

namespace SoftmaxAttnFDAux

theorem exp_lip (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this b a hb ha (by linarith)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hab)]
  have h1 : Real.exp b ≤ 1 := Real.exp_le_one_iff.mpr hb
  have h2 := Real.add_one_le_exp (a - b)
  have h3 : Real.exp a = Real.exp b * Real.exp (a - b) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h3]
  have h4 := mul_nonneg (Real.exp_pos b).le (sub_nonneg.mpr h2)
  have h5 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hab)
  linarith

theorem l1core {ι : Type} [Fintype ι] (u v : ι → ℝ) (m M δ : ℝ)
    (hmv : ∀ j, m * u j ≤ v j) (hvM : ∀ j, v j ≤ M * u j) (hmM : m * M = 1)
    (hMm : m < M) (hδ : M + m - 2 ≤ δ * (M - m)) (hS : 0 < ∑ j, u j) (hS' : 0 < ∑ j, v j) :
    ∑ j, |u j / ∑ l, u l - v j / ∑ l, v l| ≤ 2 * δ := by
  obtain ⟨S, hSd⟩ : ∃ S, S = ∑ j, u j := ⟨_, rfl⟩
  obtain ⟨S', hS'd⟩ : ∃ S', S' = ∑ j, v j := ⟨_, rfl⟩
  rw [← hSd] at hS ⊢
  rw [← hS'd] at hS' ⊢
  have hmS : m * S ≤ S' := by
    rw [hSd, hS'd, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hmv j
  have hSM : S' ≤ M * S := by
    rw [hSd, hS'd, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hvM j
  have hj : ∀ j, (M - m) * (|v j * S - u j * S'| + (v j * S - u j * S')) ≤
      2 * ((v j - m * u j) * (M * S - S')) := by
    intro j
    rcases le_or_gt 0 (v j * S - u j * S') with ht | ht
    · rw [abs_of_nonneg ht]
      have := mul_nonneg (sub_nonneg.mpr (hvM j)) (sub_nonneg.mpr hmS)
      linarith
    · rw [abs_of_neg ht]
      have := mul_nonneg (sub_nonneg.mpr (hmv j)) (sub_nonneg.mpr hSM)
      linarith
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hj j)
  have e1 : ∑ j, (v j * S - u j * S') = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hSd, ← hS'd]; ring
  have e2 : ∑ j, 2 * ((v j - m * u j) * (M * S - S')) = 2 * ((S' - m * S) * (M * S - S')) := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hSd,
      ← hS'd]
  have e3 : ∑ j, (M - m) * (|v j * S - u j * S'| + (v j * S - u j * S')) =
      (M - m) * (∑ j, |v j * S - u j * S'| + ∑ j, (v j * S - u j * S')) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [e3, e1, e2, add_zero] at hsum
  have e4 : (S' - m * S) * (M * S - S') = (M + m - 2) * (S * S') - (S' - S) ^ 2 := by
    have : m * M * (S * S) = S * S := by rw [hmM, one_mul]
    linear_combination (-1 : ℝ) * this
  have h5 := mul_le_mul_of_nonneg_right hδ (mul_pos hS hS').le
  have h6 : (M - m) * ∑ j, |v j * S - u j * S'| ≤ (M - m) * (2 * δ * (S * S')) := by
    have := sq_nonneg (S' - S)
    rw [e4] at hsum
    linarith
  have h7 := le_of_mul_le_mul_left h6 (sub_pos.mpr hMm)
  have h8 : ∀ j, |u j / S - v j / S'| = |v j * S - u j * S'| / (S * S') := by
    intro j
    rw [show u j / S - v j / S' = -((v j * S - u j * S') / (S * S')) by field_simp; ring,
      abs_neg, abs_div, abs_of_pos (mul_pos hS hS')]
  simp_rw [h8]
  rw [← Finset.sum_div, div_le_iff₀ (mul_pos hS hS')]
  exact h7

end SoftmaxAttnFDAux

theorem solution :
    (∀ (n : ℕ) (_ : 1 ≤ n) (x x' : Fin n → ℝ) (δ : ℝ), (∀ j, |x j - x' j| ≤ δ) →
      (∑ j, |softmax x j - softmax x' j| ≤ 2 * δ) ∧
      |(⨆ j, x j) - ⨆ j, x' j| ≤ δ ∧
      (∀ j, |(x j - ⨆ l, x l) - (x' j - ⨆ l, x' l)| ≤ 2 * δ) ∧
      (∀ j, |Real.exp (x j - ⨆ l, x l) - Real.exp (x' j - ⨆ l, x' l)| ≤ 2 * δ)) ∧
    (∀ (D Dh Fv Fh W ζ : ℝ), 1 ≤ D → |Fv| ≤ W * D → |Dh - D| ≤ ζ → |Fh - Fv| ≤ ζ → ζ < 1 →
      |Fh / Dh - Fv / D| ≤ (W + 1) * ζ / (1 - ζ)) := by
  constructor
  · intro n hn x x' δ h
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (h ⟨0, hn⟩)
    have hsup : ∀ (y y' : Fin n → ℝ), (∀ j, |y j - y' j| ≤ δ) → (⨆ j, y j) ≤ (⨆ j, y' j) + δ :=
      fun y y' hy => ciSup_le fun j => by
        have h1 := le_ciSup (Finite.bddAbove_range y') j
        have h2 := (abs_le.mp (hy j)).2
        linarith
    have hb : |(⨆ j, x j) - ⨆ j, x' j| ≤ δ := abs_le.mpr
      ⟨by linarith [hsup x' x (fun j => by rw [abs_sub_comm]; exact h j)],
       by linarith [hsup x x' h]⟩
    have hc : ∀ j, |(x j - ⨆ l, x l) - (x' j - ⨆ l, x' l)| ≤ 2 * δ := by
      intro j
      have h1 := abs_le.mp hb
      have h2 := abs_le.mp (h j)
      exact abs_le.mpr ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
    refine ⟨?_, hb, hc, fun j => le_trans (SoftmaxAttnFDAux.exp_lip _ _
      (sub_nonpos.mpr (le_ciSup (Finite.bddAbove_range x) j))
      (sub_nonpos.mpr (le_ciSup (Finite.bddAbove_range x') j))) (hc j)⟩
    rcases hδ0.eq_or_lt with hz | hpos
    · have hxx : x = x' := funext fun j => by
        have h1 := h j
        rw [← hz] at h1
        have h2 := abs_nonpos_iff.mp h1
        linarith
      rw [hxx, ← hz]
      simp
    · have hm1 : Real.exp (-δ) < 1 := by
        have := Real.exp_lt_exp.mpr (by linarith : -δ < 0)
        rwa [Real.exp_zero] at this
      have hM1 : 1 < Real.exp δ := by
        have := Real.exp_lt_exp.mpr hpos
        rwa [Real.exp_zero] at this
      have hmM : Real.exp (-δ) * Real.exp δ = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h1m : 1 - Real.exp (-δ) ≤ δ := by linarith [Real.add_one_le_exp (-δ)]
      have hδ' : Real.exp δ + Real.exp (-δ) - 2 ≤ δ * (Real.exp δ - Real.exp (-δ)) := by
        have e : Real.exp δ + Real.exp (-δ) - 2 = (Real.exp δ - 1) * (1 - Real.exp (-δ)) := by
          linear_combination hmM
        have h2 := mul_le_mul_of_nonneg_left h1m (by linarith : 0 ≤ Real.exp δ - 1)
        have h3 := mul_nonneg hpos.le (by linarith : 0 ≤ 1 - Real.exp (-δ))
        rw [e]
        linarith
      have key := SoftmaxAttnFDAux.l1core (fun j => Real.exp (x j)) (fun j => Real.exp (x' j))
        (Real.exp (-δ)) (Real.exp δ) δ
        (fun j => by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (h j)).2]))
        (fun j => by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (h j)).1]))
        hmM (by linarith) hδ'
        (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty)
        (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty)
      exact key
  · intro D Dh Fv Fh W ζ hD hF hDh hFh hζ
    have hζ0 : 0 ≤ ζ := le_trans (abs_nonneg _) hDh
    have hDh0 : 1 - ζ ≤ Dh := by have := (abs_le.mp hDh).1; linarith
    have hDhp : 0 < Dh := by linarith
    have hDp : 0 < D := by linarith
    have hW : 0 ≤ W := by
      by_contra hc
      push_neg at hc
      have := abs_nonneg Fv
      nlinarith
    have e : Fh / Dh - Fv / D = (Fh - Fv) / Dh + Fv * (D - Dh) / (D * Dh) := by
      field_simp; ring
    rw [e]
    calc |(Fh - Fv) / Dh + Fv * (D - Dh) / (D * Dh)|
        ≤ |(Fh - Fv) / Dh| + |Fv * (D - Dh) / (D * Dh)| := abs_add_le _ _
      _ ≤ ζ / Dh + W * ζ / Dh := by
          apply add_le_add
          · rw [abs_div, abs_of_pos hDhp]; exact div_le_div_of_nonneg_right hFh hDhp.le
          · rw [abs_div, abs_mul, abs_of_pos (mul_pos hDp hDhp),
              div_le_div_iff₀ (mul_pos hDp hDhp) hDhp]
            have hDD : |D - Dh| ≤ ζ := by rw [abs_sub_comm]; exact hDh
            have h1 : |Fv| * |D - Dh| ≤ W * D * ζ :=
              mul_le_mul hF hDD (abs_nonneg _) (mul_nonneg hW hDp.le)
            have h2 := mul_le_mul_of_nonneg_right h1 hDhp.le
            linarith
      _ = (W + 1) * ζ / Dh := by ring
      _ ≤ (W + 1) * ζ / (1 - ζ) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hDh0
