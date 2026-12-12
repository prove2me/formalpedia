-- Prove2me | solution 1 for SymBoolFunc.exists_trimmed_hankel_rank
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:48.253785+00:00
-- url     : https://prove2.me/submissions/9b380311-c73b-4af9-b4ed-e3374df01de7

import Mathlib
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank

section

namespace SymBoolFunc

open Matrix

variable {K : Type*} [Field K]

/-- A rank-at-most-one matrix has zero two-by-two minors, without requiring distinct indices. -/
theorem two_by_two_minor_eq_zero_of_rank_le_one {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hM : M.rank ≤ 1) (i j k l : Fin n) : M i k * M j l - M i l * M j k = 0 := by
  let N := M.submatrix ![i, j] ![k, l]
  have hr : N.rank ≤ 1 := (Matrix.rank_submatrix_le M _ _).trans hM
  have hdet : N.det = 0 := by
    by_contra hn
    have h := Matrix.rank_of_det_ne_zero hn
    simp only [Fintype.card_fin] at h
    omega
  simpa only [N, Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons] using hdet

/-- For a singular matrix, a nonzero cofactor forces its adjugate to have rank at most one. -/
theorem rank_adjugate_le_one_of_cofactor_ne_zero {d : ℕ}
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hM : M.det = 0)
    (i j : Fin (d + 1)) (hij : M.adjugate i j ≠ 0) : M.adjugate.rank ≤ 1 := by
  have hminor : (M.submatrix j.succAbove i.succAbove).det ≠ 0 := by
    intro h
    apply hij
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, h, mul_zero]
  have hrank : d ≤ M.rank := by
    have h := Matrix.rank_submatrix_le M j.succAbove i.succAbove
    rwa [Matrix.rank_of_det_ne_zero hminor, Fintype.card_fin] at h
  have hmul : M * M.adjugate = 0 := by rw [Matrix.mul_adjugate, hM, zero_smul]
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero hmul
  simp only [Fintype.card_fin] at hr
  omega

/-- Opposite nonzero cofactors of a singular matrix force the corresponding diagonal
cofactors to be nonzero. -/
theorem diagonal_cofactors_ne_zero {d : ℕ}
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hM : M.det = 0)
    (i j : Fin (d + 1)) (hij : M.adjugate i j ≠ 0) (hji : M.adjugate j i ≠ 0) :
    M.adjugate i i ≠ 0 ∧ M.adjugate j j ≠ 0 := by
  have hr := rank_adjugate_le_one_of_cofactor_ne_zero M hM i j hij
  have h := two_by_two_minor_eq_zero_of_rank_le_one M.adjugate hr i j i j
  have he : M.adjugate i i * M.adjugate j j = M.adjugate i j * M.adjugate j i :=
    sub_eq_zero.mp h
  have hp : M.adjugate i i * M.adjugate j j ≠ 0 := he ▸ mul_ne_zero hij hji
  exact mul_ne_zero_iff.mp hp

omit [Field K] in
theorem hankel_submatrix_castSucc (x : ℕ → K) (k d : ℕ) :
    (hankel x k (d + 1)).submatrix Fin.castSucc Fin.castSucc = hankel x k d := rfl

omit [Field K] in
theorem hankel_submatrix_castSucc_succ (x : ℕ → K) (k d : ℕ) :
    (hankel x k (d + 1)).submatrix Fin.castSucc Fin.succ = hankel x (k + 1) d := by
  ext i j
  simp only [hankel, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_castSucc, Fin.val_succ]
  congr 1
  omega

omit [Field K] in
theorem hankel_submatrix_succ_castSucc (x : ℕ → K) (k d : ℕ) :
    (hankel x k (d + 1)).submatrix Fin.succ Fin.castSucc = hankel x (k + 1) d := by
  ext i j
  simp only [hankel, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_castSucc, Fin.val_succ]
  congr 1
  omega

omit [Field K] in
theorem hankel_submatrix_succ (x : ℕ → K) (k d : ℕ) :
    (hankel x k (d + 1)).submatrix Fin.succ Fin.succ = hankel x (k + 2) d := by
  ext i j
  simp only [hankel, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ]
  congr 1
  omega

/-- A nonzero interior order-`d` determinant propagates to both neighbors when the
enclosing order-`d+1` determinant is zero. -/
theorem hankel_neighbors_ne_zero (x : ℕ → K) (k d : ℕ)
    (hbig : hankelDet x k (d + 1) = 0) (hmid : hankelDet x (k + 1) d ≠ 0) :
    hankelDet x k d ≠ 0 ∧ hankelDet x (k + 2) d ≠ 0 := by
  have h01 : (hankel x k (d + 1)).adjugate 0 (Fin.last d) ≠ 0 := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Fin.succAbove_zero,
      hankel_submatrix_castSucc_succ]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hmid
  have h10 : (hankel x k (d + 1)).adjugate (Fin.last d) 0 ≠ 0 := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero, Fin.succAbove_last,
      hankel_submatrix_succ_castSucc]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hmid
  obtain ⟨h00, h11⟩ := diagonal_cofactors_ne_zero (hankel x k (d + 1)) hbig
    0 (Fin.last d) h01 h10
  constructor
  · intro h
    apply h11
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last,
      hankel_submatrix_castSucc, show (hankel x k d).det = 0 from h, mul_zero]
  · intro h
    apply h00
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero,
      hankel_submatrix_succ, show (hankel x (k + 2) d).det = 0 from h, mul_zero]

end SymBoolFunc

end

section

namespace SymBoolFunc

variable {K : Type*} [Field K]

/-- Local propagation through a finite interval reaches both endpoints. -/
theorem nonzero_on_interval_of_neighbors (a : ℕ → K) {N j : ℕ}
    (hj0 : 0 < j) (hjN : j < N) (hj : a j ≠ 0)
    (hprop : ∀ k, k + 2 ≤ N → a (k + 1) ≠ 0 → a k ≠ 0 ∧ a (k + 2) ≠ 0) :
    ∀ k, k ≤ N → a k ≠ 0 := by
  have hleft : ∀ k, k ≤ j → a k ≠ 0 := by
    intro k hk
    exact Nat.decreasingInduction' (fun l hlj _ hl ↦ (hprop l (by omega) hl).1) hk hj
  have hright : ∀ k, j ≤ k → k ≤ N → a k ≠ 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ ↦ hj
    | succ k hk ih =>
      intro hkN
      have hk0 : 0 < k := hj0.trans_le hk
      have hki : a (k - 1 + 1) ≠ 0 := by
        rw [Nat.sub_add_cancel hk0]
        exact ih (by omega)
      have h := (hprop (k - 1) (by omega) hki).2
      simpa only [show k - 1 + 2 = k + 1 by omega] using h
  intro k hk
  by_cases hkj : k ≤ j
  · exact hleft k hkj
  · exact hright k (by omega) hk

/-- An interior nonzero minor makes the whole consecutive minor sequence nonzero. -/
theorem hankel_nonzero_throughout (x : ℕ → K) {L d j : ℕ}
    (hdL : 2 * d + 1 ≤ L) (hj0 : 0 < j) (hjL : j + 2 * d ≤ L)
    (hj : hankelDet x j d ≠ 0)
    (hzero : ∀ k, k + 2 * (d + 1) ≤ L + 1 → hankelDet x k (d + 1) = 0) :
    ∀ k, k + 2 * d ≤ L + 1 → hankelDet x k d ≠ 0 := by
  have h := nonzero_on_interval_of_neighbors (fun k ↦ hankelDet x k d)
    (N := L + 1 - 2 * d) hj0 (by omega) hj (fun k hk hmid ↦
      hankel_neighbors_ne_zero x k d (hzero k (by omega)) hmid)
  exact fun k hk ↦ h k (by omega)

theorem hankelDet_shift (x : ℕ → K) (s k d : ℕ) :
    hankelDet (fun i ↦ x (s + i)) k d = hankelDet x (s + k) d := by
  unfold hankelDet
  congr 1
  ext i j
  simp only [hankel, Matrix.of_apply]
  congr 1
  omega

/-- The determinant part of symmetric trimming. At most `D-1` symbols are removed
from each end. The surviving block is zero, or has a full nonzero order-`d` minor
sequence and a zero order-`d+1` sequence. -/
theorem exists_trimmed_hankel_rank__sol (x : ℕ → K) (D L : ℕ) (hL : 2 * D + 1 ≤ L)
    (hzero : ∀ k, k + 2 * D ≤ L + 1 → hankelDet x k D = 0) :
    ∃ t, t < D ∧
      ((∀ k, t ≤ k → k < L - t → x k = 0) ∨
        ∃ d, 0 < d ∧ d + t < D ∧
          (∀ k, t ≤ k → k + 2 * d ≤ L - t + 1 → hankelDet x k d ≠ 0) ∧
          (∀ k, t ≤ k → k + 2 * (d + 1) ≤ L - t + 1 → hankelDet x k (d + 1) = 0)) := by
  classical
  induction D generalizing x L with
  | zero =>
    have h := hzero 0 (by omega)
    simp at h
  | succ D ih =>
    by_cases hD : D = 0
    · subst D
      refine ⟨0, by omega, Or.inl ?_⟩
      intro k _ hk
      have h := hzero k (by omega)
      simpa using h
    · by_cases hint : ∃ j, 0 < j ∧ j + 2 * D ≤ L ∧ hankelDet x j D ≠ 0
      · obtain ⟨j, hj0, hjL, hj⟩ := hint
        refine ⟨0, by omega, Or.inr ⟨D, by omega, by omega, ?_, ?_⟩⟩
        · intro k _ hk
          exact hankel_nonzero_throughout x (by omega) hj0 hjL hj hzero k (by simpa using hk)
        · intro k _ hk
          exact hzero k (by simpa using hk)
      · have hsmall (k : ℕ) (hk0 : 0 < k) (hkL : k + 2 * D ≤ L) :
            hankelDet x k D = 0 := by
          by_contra hk
          exact hint ⟨k, hk0, hkL, hk⟩
        have hshift (k : ℕ) (hk : k + 2 * D ≤ L - 2 + 1) :
            hankelDet (fun i ↦ x (1 + i)) k D = 0 := by
          rw [hankelDet_shift]
          exact hsmall (1 + k) (by omega) (by omega)
        obtain ⟨t, ht, hz | ⟨d, hd0, hdt, hnonzero, hnext⟩⟩ :=
          ih (fun i ↦ x (1 + i)) (L - 2) (by omega) hshift
        · refine ⟨t + 1, by omega, Or.inl ?_⟩
          intro k hkt hkL
          have h := hz (k - 1) (by omega) (by omega)
          simpa only [Nat.add_sub_of_le (show 1 ≤ k by omega)] using h
        · refine ⟨t + 1, by omega, Or.inr ⟨d, hd0, by omega, ?_, ?_⟩⟩
          · intro k hkt hkL
            have h := hnonzero (k - 1) (by omega) (by omega)
            rw [hankelDet_shift] at h
            simpa only [show 1 + (k - 1) = k by omega] using h
          · intro k hkt hkL
            have h := hnext (k - 1) (by omega) (by omega)
            rw [hankelDet_shift] at h
            simpa only [show 1 + (k - 1) = k by omega] using h

end SymBoolFunc

end

theorem solution.{u_1} : type_of% @SymBoolFunc.exists_trimmed_hankel_rank__sol.{u_1} := @SymBoolFunc.exists_trimmed_hankel_rank__sol.{u_1}
