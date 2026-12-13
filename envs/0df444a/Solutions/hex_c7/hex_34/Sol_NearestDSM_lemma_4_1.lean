-- Prove2me | solution 1 for NearestDSM.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-13T01:40:12.751597+00:00
-- url     : https://prove2.me/submissions/12cdb60f-f61b-4156-8513-8b14ad7a8568

import Mathlib
import Definitions.hex_87.hex_69.Def_NearestDSM_Fres
import Definitions.hex_65.hex_cd.Def_NearestDSM_Xmat

open NearestDSM Matrix

private lemma abs_Ymat_sub_le {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (y ys : Dual n) (a b : Fin (n + 1)) :
    |Ymat Xh y a b - Ymat Xh ys a b| ≤ 2 * ‖y - ys‖ := by
  have hsub : Ymat Xh y a b - Ymat Xh ys a b =
      ((Amat n)ᵀ *ᵥ WithLp.ofLp (y - ys)) (a, b) := by
    rw [Ymat, Ymat, add_sub_add_left_eq_sub]
    change ((Amat n)ᵀ *ᵥ WithLp.ofLp y - (Amat n)ᵀ *ᵥ WithLp.ofLp ys) (a, b) = _
    rw [← Matrix.mulVec_sub, ← WithLp.ofLp_sub]
  rw [hsub]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Amat, Matrix.of_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hcol :
      (∑ j : Fin (n + 1),
        (if b = j then (1 : ℝ) else 0) * WithLp.ofLp (y - ys) (Sum.inl j)) =
        (y - ys) (Sum.inl b) := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · simp
  have hrow :
      |∑ r : Fin n,
        (if a = Fin.castSucc r then (1 : ℝ) else 0) * WithLp.ofLp (y - ys) (Sum.inr r)| ≤
        ‖y - ys‖ := by
    refine Fin.lastCases ?_ ?_ a
    · have h0 :
          (∑ r : Fin n,
            (if Fin.last n = Fin.castSucc r then (1 : ℝ) else 0) *
              WithLp.ofLp (y - ys) (Sum.inr r)) = 0 :=
        Finset.sum_eq_zero fun r _ => by simp [(Fin.castSucc_lt_last r).ne.symm]
      rw [h0, abs_zero]
      exact norm_nonneg _
    · intro r₀
      have h1 :
          (∑ r : Fin n,
            (if Fin.castSucc r₀ = Fin.castSucc r then (1 : ℝ) else 0) *
              WithLp.ofLp (y - ys) (Sum.inr r)) = (y - ys) (Sum.inr r₀) := by
        rw [Finset.sum_eq_single r₀]
        · simp
        · intro r _ hr
          simp [Fin.castSucc_inj, hr.symm]
        · simp
      rw [h1, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (y - ys) (Sum.inr r₀)
  have hcol_le : |(y - ys) (Sum.inl b)| ≤ ‖y - ys‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (y - ys) (Sum.inl b)
  rw [hcol]
  calc |(y - ys) (Sum.inl b) +
          ∑ r : Fin n,
            (if a = Fin.castSucc r then (1 : ℝ) else 0) * WithLp.ofLp (y - ys) (Sum.inr r)|
      ≤ |(y - ys) (Sum.inl b)| +
          |∑ r : Fin n,
            (if a = Fin.castSucc r then (1 : ℝ) else 0) * WithLp.ofLp (y - ys) (Sum.inr r)| :=
        abs_add_le _ _
    _ ≤ ‖y - ys‖ + ‖y - ys‖ := add_le_add hcol_le hrow
    _ = 2 * ‖y - ys‖ := (two_mul _).symm

private lemma pos_Xmat_iff {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (y : Dual n) (a b : Fin (n + 1)) :
    0 < Xmat Xh y a b ↔ 0 < Ymat Xh y a b := by
  rw [Xmat, lt_max_iff]
  simp

private lemma Xmat_add_neg_Ymat {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (y : Dual n) (a b : Fin (n + 1)) :
    Xmat Xh y a b + max (-Ymat Xh y a b) 0 = |Ymat Xh y a b| := by
  rw [Xmat]
  rcases le_total 0 (Ymat Xh y a b) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]

theorem solution {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ys : Dual n)
    (hs : Fres Xh ys = 0) :
    (∃ ε > 0, ∀ y : Dual n, ‖y - ys‖ < ε → ∀ a b, 0 < Xmat Xh ys a b → 0 < Xmat Xh y a b) ∧
      ((∀ a b, 0 < Xmat Xh ys a b + max (-Ymat Xh ys a b) 0) →
        ∃ ε > 0, ∀ y : Dual n, ‖y - ys‖ < ε →
          ∀ a b, (0 < Xmat Xh ys a b ↔ 0 < Xmat Xh y a b)) := by
  let _ := hs
  refine ⟨?_, ?_⟩
  · let S : Finset (Fin (n + 1) × Fin (n + 1)) :=
      Finset.univ.filter fun p => 0 < Ymat Xh ys p.1 p.2
    by_cases hS : S.Nonempty
    · let m : ℝ := S.inf' hS fun p => Ymat Xh ys p.1 p.2
      have hm : 0 < m := (Finset.lt_inf'_iff hS).mpr fun p hp => (Finset.mem_filter.mp hp).2
      refine ⟨m / 2, half_pos hm, fun y hy a b hpos => ?_⟩
      rw [pos_Xmat_iff] at hpos ⊢
      have hmem : (a, b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      have hm_le : m ≤ Ymat Xh ys a b :=
        Finset.inf'_le (fun p : Fin (n + 1) × Fin (n + 1) => Ymat Xh ys p.1 p.2) hmem
      have hlt : |Ymat Xh y a b - Ymat Xh ys a b| < m :=
        (abs_Ymat_sub_le Xh y ys a b).trans_lt (by linarith)
      linarith [(abs_lt.mp hlt).1]
    · refine ⟨1, zero_lt_one, fun y _ a b hpos => ?_⟩
      rw [pos_Xmat_iff] at hpos
      exact False.elim (hS ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩)
  · intro hsc
    have hne : (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).Nonempty :=
      ⟨(0, 0), Finset.mem_univ _⟩
    set f : Fin (n + 1) × Fin (n + 1) → ℝ := fun p => |Ymat Xh ys p.1 p.2|
    have hm : 0 < Finset.univ.inf' hne f := (Finset.lt_inf'_iff hne).mpr fun p _ => by
      simpa only [f, Xmat_add_neg_Ymat] using hsc p.1 p.2
    refine ⟨Finset.univ.inf' hne f / 2, half_pos hm, fun y hy a b => ?_⟩
    have hm_le : Finset.univ.inf' hne f ≤ f (a, b) := Finset.inf'_le f (Finset.mem_univ (a, b))
    have habs : |Ymat Xh y a b - Ymat Xh ys a b| < |Ymat Xh ys a b| := by
      calc |Ymat Xh y a b - Ymat Xh ys a b|
          ≤ 2 * ‖y - ys‖ := abs_Ymat_sub_le Xh y ys a b
        _ < Finset.univ.inf' hne f := by linarith
        _ ≤ |Ymat Xh ys a b| := hm_le
    rw [pos_Xmat_iff, pos_Xmat_iff]
    refine ⟨fun hps => ?_, fun hpy => ?_⟩
    · rw [abs_of_pos hps] at habs
      linarith [(abs_lt.mp habs).1]
    · by_contra hle
      have hneg : Ymat Xh ys a b ≤ 0 := not_lt.mp hle
      rw [abs_of_nonpos hneg] at habs
      linarith [(abs_lt.mp habs).2]
