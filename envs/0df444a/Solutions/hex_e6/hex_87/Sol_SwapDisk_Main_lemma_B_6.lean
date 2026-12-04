-- Prove2me | solution 1 for SwapDisk.Main.lemma_B_6
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T03:53:35.249535+00:00
-- url     : https://prove2.me/submissions/c59f47c4-2492-4f74-bb3f-36f7c9837dfc

import Mathlib
import Definitions.hex_42.hex_bc.Def_SwapDisk_Main_Regret

open SwapDisk.Main

namespace SwapDiskAux

theorem log_one_sub_ge (z : ℝ) (h : |z| ≤ 1 / 2) : -z - z ^ 2 ≤ Real.log (1 - z) := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rcases le_or_gt 0 z with hz | hz
  · have hs := Real.abs_log_sub_add_sum_range_le (x := z) (by rw [abs_of_nonneg hz]; linarith) 4
    rw [abs_of_nonneg hz] at hs
    have hs' := (abs_le.mp hs).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs'
    norm_num at hs'
    have hb : z ^ 5 / (1 - z) ≤ 2 * z ^ 5 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_nonneg hz 5]
    have h3 : z ^ 3 ≤ z ^ 2 / 2 := by
      have := mul_nonneg (sq_nonneg z) (sub_nonneg.mpr h2)
      nlinarith [this]
    have h4 : z ^ 4 ≤ z ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_left h3 hz
      nlinarith [this, h3]
    have h5 : z ^ 5 ≤ z ^ 2 / 8 := by
      have := mul_le_mul_of_nonneg_left h4 hz
      nlinarith [this, h3]
    linarith [sq_nonneg z]
  · have hu := Real.one_sub_inv_le_log_of_pos (x := 1 - z) (by linarith)
    have hne : (1 - z) ≠ 0 := by linarith
    have h3 : -z - z ^ 2 ≤ 1 - (1 - z)⁻¹ := by
      rw [← sub_nonneg]
      have e : 1 - (1 - z)⁻¹ - (-z - z ^ 2) = (-z) ^ 3 / (1 - z) := by
        field_simp
        ring
      rw [e]
      exact div_nonneg (pow_nonneg (by linarith) 3) (by linarith)
    linarith

theorem core {T : ℕ} (a : Fin T → ℝ) (η π B : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 4) (hπ : 0 < π)
    (ha : ∀ t, |a t| ≤ 2) (hB : π * ∏ t, (1 + η * a t) ≤ B) :
    ∑ t, a t ≤ η * ∑ t, a t ^ 2 + Real.log (B / π) / η := by
  have hz : ∀ t, |η * a t| ≤ 1 / 2 := by
    intro t
    rw [abs_mul, abs_of_pos hη]
    calc η * |a t| ≤ η * 2 := mul_le_mul_of_nonneg_left (ha t) hη.le
      _ ≤ 1 / 2 := by linarith
  have hfac : ∀ t, 0 < 1 + η * a t := fun t => by
    have := (abs_le.mp (hz t)).1
    linarith
  have hprod : 0 < ∏ t, (1 + η * a t) := Finset.prod_pos fun t _ => hfac t
  have hle : ∏ t, (1 + η * a t) ≤ B / π := by
    rw [le_div_iff₀ hπ, mul_comm]
    exact hB
  have hterm : ∀ t, η * a t - (η * a t) ^ 2 ≤ Real.log (1 + η * a t) := by
    intro t
    have h1 := log_one_sub_ge (-(η * a t)) (by rw [abs_neg]; exact hz t)
    rw [neg_neg, neg_sq, sub_neg_eq_add] at h1
    exact h1
  have hsum := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => hterm t)
  have hexp : Real.exp (∑ t, Real.log (1 + η * a t)) = ∏ t, (1 + η * a t) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl (fun t _ => Real.exp_log (hfac t))
  have hlog : ∑ t, Real.log (1 + η * a t) ≤ Real.log (B / π) := by
    have h1 := Real.log_le_log hprod hle
    rw [← hexp, Real.log_exp] at h1
    exact h1
  have hS : ∑ t, (η * a t - (η * a t) ^ 2) = η * ∑ t, a t - η ^ 2 * ∑ t, a t ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [hS] at hsum
  have e : η * (η * ∑ t, a t ^ 2 + Real.log (B / π) / η) =
      η ^ 2 * ∑ t, a t ^ 2 + Real.log (B / π) := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hη
  rw [e]
  linarith

end SwapDiskAux

theorem solution {J C P : Type} [Fintype P] [DecidableEq J] (T : ℕ) (con : P → C)
    (η π : P → ℝ) (jc : C → J) (hc : C → E2 → ℝ)
    (hπ : ∀ p, 0 < π p) (hπsum : ∑ p, π p = 1) (hη : ∀ p, 0 < η p ∧ η p ≤ 1 / 4)
    (hh : ∀ (c : C) (g : Disk), |hc c (g : E2)| ≤ 2)
    (tag : Fin T → J) (g : Fin T → Disk) (B : ℝ)
    (hB : ∑ p, π p * ∏ t, (1 + η p * (if tag t = jc (con p) then hc (con p) (g t : E2) else 0))
      ≤ B) (p : P) :
    ∑ t, (if tag t = jc (con p) then hc (con p) (g t : E2) else 0) ≤
        η p * ∑ t, (if tag t = jc (con p) then hc (con p) (g t : E2) else 0) ^ 2 +
          Real.log (B / π p) / η p ∧
    η p * ∑ t, (if tag t = jc (con p) then hc (con p) (g t : E2) else 0) ^ 2 +
          Real.log (B / π p) / η p ≤
        4 * η p * tagCount tag (jc (con p)) + Real.log (B / π p) / η p := by
  have habs : ∀ (p' : P) (t : Fin T),
      |(if tag t = jc (con p') then hc (con p') (g t : E2) else 0)| ≤ 2 := by
    intro p' t
    split_ifs
    · exact hh _ _
    · norm_num
  have hgen : ∀ (p' : P) (t : Fin T),
      0 ≤ 1 + η p' * (if tag t = jc (con p') then hc (con p') (g t : E2) else 0) := by
    intro p' t
    have h1 := abs_le.mp (habs p' t)
    have h2 := hη p'
    nlinarith
  have hBp : π p * ∏ t, (1 + η p * (if tag t = jc (con p) then hc (con p) (g t : E2) else 0)) ≤ B :=
    le_trans (Finset.single_le_sum (f := fun p' => π p' *
      ∏ t, (1 + η p' * (if tag t = jc (con p') then hc (con p') (g t : E2) else 0)))
      (fun p' _ => mul_nonneg (hπ p').le (Finset.prod_nonneg (fun t _ => hgen p' t)))
      (Finset.mem_univ p)) hB
  constructor
  · exact SwapDiskAux.core _ (η p) (π p) B (hη p).1 (hη p).2 (hπ p) (habs p) hBp
  · have hsq : ∑ t, (if tag t = jc (con p) then hc (con p) (g t : E2) else 0) ^ 2 ≤
        4 * (tagCount tag (jc (con p)) : ℝ) := by
      have h1 : ∀ t ∈ (Finset.univ : Finset (Fin T)),
          (if tag t = jc (con p) then hc (con p) (g t : E2) else 0) ^ 2 ≤
            (if tag t = jc (con p) then (4 : ℝ) else 0) := by
        intro t _
        by_cases ht : tag t = jc (con p)
        · rw [if_pos ht, if_pos ht]
          have := abs_le.mp (hh (con p) (g t))
          nlinarith
        · rw [if_neg ht, if_neg ht]
          norm_num
      have h2 : ∑ t, (if tag t = jc (con p) then (4 : ℝ) else 0) =
          4 * (tagCount tag (jc (con p)) : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rfl
      rw [← h2]
      exact Finset.sum_le_sum h1
    have h3 := mul_le_mul_of_nonneg_left hsq (hη p).1.le
    have e : η p * (4 * (tagCount tag (jc (con p)) : ℝ)) = 4 * η p * tagCount tag (jc (con p)) := by
      ring
    rw [e] at h3
    linarith
