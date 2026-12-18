-- Prove2me | solution 1 for Han2026Stern.coro_parity
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T06:06:58.004137+00:00
-- url     : https://prove2.me/submissions/30904ebf-d8d4-428d-9a56-55a1d157c491

import Theorems.hex_e3.hex_fd.Thm_Han2026Stern_psi_mahler

open Han2026Stern PowerSeries Finset

section
variable {R : Type} [CommRing R]

private noncomputable def toe (F : PowerSeries R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.val ≤ i.val then coeff (i.val - j.val) F else 0

private theorem toe_det {F : PowerSeries R} (hf : coeff 0 F = 1) (n : ℕ) :
    (toe F n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [toe, hf]
  · intro i j hij
    exact if_neg (not_le_of_gt (show i.val < j.val from hij))

private theorem toe_sum {n : ℕ} (F : PowerSeries R) (i : Fin n) (b : ℕ → R) :
    (∑ k, toe F n i k * b k.val) = ∑ k ∈ range (i.val + 1), coeff (i.val - k) F * b k := by
  unfold toe
  simp only [Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k => (if k ≤ i.val then coeff (i.val - k) F else 0) * b k)]
  rw [← sum_subset (s₁ := range (i.val + 1)) (range_mono i.isLt)]
  · exact sum_congr rfl fun k hk => by rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hk))]
  · intro k _ hk
    rw [if_neg (by simp at hk; omega), zero_mul]

private theorem toe_first {n : ℕ} (F G : PowerSeries R) (i : Fin n) :
    (∑ k, toe G n i k * coeff k.val F) = coeff i.val (F * G) := by
  rw [toe_sum G i (fun j => coeff j F), coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun k _ => mul_comm _ _

private theorem split_conv {F G : PowerSeries R} (h : F * G = 1) (i j : ℕ) :
    (∑ k ∈ range (i + 1), coeff (i - k) G * coeff (k + (j + 1)) F) =
    -(∑ k ∈ range (j + 1), coeff (j - k) F * coeff (i + 1 + k) G) := by
  have hh := congrArg (coeff (i + 1 + j)) (show G * F = 1 by rw [mul_comm, h])
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one, if_neg (by omega),
    show (i + 1 + j).succ = i + 1 + (j + 1) by omega, sum_range_add] at hh
  apply eq_neg_of_add_eq_zero_left
  refine Eq.trans ?_ hh
  congr 1
  · rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    dsimp
    rw [show i - (i - k) = k by omega, show i + 1 + j - k = i - k + (j + 1) by omega]
  · refine sum_congr rfl fun k hk => ?_
    dsimp
    rw [mul_comm, show i + 1 + j - (i + 1 + k) = j - k by omega]

private noncomputable def hm (F : PowerSeries R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => coeff (i.val + j.val) F

private theorem tail_det {n : ℕ} {F G : PowerSeries R} (hf : coeff 0 F = 1) (h : F * G = 1)
    (d : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (ha : ∀ i j, A i j = ∑ k ∈ range (i.val + d + 1),
      coeff (i.val + d - k) G * coeff (k + (j.val + 1)) F) :
    A.det = (Matrix.of fun i j : Fin n => -coeff (i.val + j.val + (d + 1)) G).det := by
  let B := Matrix.of fun i j : Fin n => -coeff (i.val + j.val + (d + 1)) G
  have he : A = B * (toe F n).transpose := by
    ext i j
    rw [ha, split_conv h, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, B, Matrix.of_apply, neg_mul, sum_neg_distrib]
    congr 1
    simp_rw [mul_comm (coeff (_ + _ + _) G)]
    rw [toe_sum F j (fun k => coeff (i.val + k + (d + 1)) G)]
    exact sum_congr rfl fun k _ => by rw [show i.val + d + 1 + k = i.val + k + (d + 1) by omega]
  rw [he, Matrix.det_mul, Matrix.det_transpose, toe_det hf, mul_one]

private theorem shift_det {F G : PowerSeries R} (hf : coeff 0 F = 1) (hg : coeff 0 G = 1)
    (h : F * G = 1) (n : ℕ) :
    (hm (X * F) (n + 2)).det =
      -(Matrix.of fun i j : Fin n => -coeff (i.val + j.val + 3) G).det := by
  let A := toe G (n + 2) * hm (X * F) (n + 2)
  have col0 (i : Fin (n + 2)) : A i 0 = if i = (0 : Fin (n + 1)).succ then 1 else 0 := by
    simp only [A, Matrix.mul_apply, hm, Matrix.of_apply, Fin.val_zero, add_zero]
    rw [toe_first, mul_assoc, h, mul_one, coeff_X]
    simp [Fin.ext_iff]
  have col1 (i : Fin (n + 2)) : A i (0 : Fin (n + 1)).succ = if i = 0 then 1 else 0 := by
    simp only [A, Matrix.mul_apply, hm, Matrix.of_apply, Fin.val_succ, Fin.val_zero,
      coeff_succ_X_mul]
    rw [toe_first, h, coeff_one]
    simp only [Fin.val_eq_zero_iff]
  have hA : (hm (X * F) (n + 2)).det = A.det := by
    rw [show A = _ from rfl, Matrix.det_mul, toe_det hg, one_mul]
  rw [hA, Matrix.det_succ_column_zero]
  simp only [col0, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    if_true, Fin.val_succ, Fin.val_zero, zero_add, pow_one, neg_one_mul]
  rw [Matrix.det_succ_column_zero]
  simp only [Matrix.submatrix_apply, col1, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
    Fin.val_succ, Fin.val_zero]
  rw [sum_eq_single (0 : Fin (n + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    have ht := tail_det hf h 2 (A.submatrix (fun i : Fin n => i.succ.succ)
      (fun i : Fin n => i.succ.succ)) (by
      intro i j
      simp only [Matrix.submatrix_apply, A, Matrix.mul_apply, hm, Matrix.of_apply,
        Fin.val_succ, ← Nat.add_assoc, coeff_succ_X_mul]
      exact toe_sum G i.succ.succ (fun k => coeff (k + (j.val + 1)) F))
    simpa [Matrix.submatrix_submatrix, Function.comp_def, Fin.succAbove] using congrArg Neg.neg ht
  · intro i _ hi
    have hn : i.val ≠ 0 := by simpa using hi
    simp [show ¬i.val < 0 + 1 by omega]
  · simp

private theorem unit_det {F G : PowerSeries R} (hf : coeff 0 F = 1) (hg : coeff 0 G = 1)
    (h : F * G = 1) (n : ℕ) :
    (hm F (n + 1)).det =
      (Matrix.of fun i j : Fin n => -coeff (i.val + j.val + 2) G).det := by
  let A := toe G (n + 1) * hm F (n + 1)
  have col0 (i : Fin (n + 1)) : A i 0 = if i = 0 then 1 else 0 := by
    simp only [A, Matrix.mul_apply, hm, Matrix.of_apply, Fin.val_zero, add_zero]
    rw [toe_first, h, coeff_one]
    simp only [Fin.val_eq_zero_iff]
  have hA : (hm F (n + 1)).det = A.det := by
    rw [show A = _ from rfl, Matrix.det_mul, toe_det hg, one_mul]
  rw [hA, Matrix.det_succ_column_zero]
  simp only [col0, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    if_true, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  apply tail_det hf h 1
  intro i j
  simp only [Matrix.submatrix_apply, A, Matrix.mul_apply, hm, Matrix.of_apply, Fin.val_succ]
  exact toe_sum G i.succ (fun k => coeff (k + (j.val + 1)) F)

end

private noncomputable def P : PowerSeries (ZMod 2) := mk fun i => (psi i : ZMod 2)

private theorem quad : P * (1 + X + X ^ 2 + X ^ 3 * P) = 1 := by
  have h : (1 + X + X ^ 2) * P = 1 + X ^ 3 * expand 2 (by decide) P := by
    ext n
    rw [add_mul, add_mul, one_mul, map_add, map_add, coeff_X_pow_mul', map_add,
      coeff_X_pow_mul', coeff_expand, coeff_one, ← pow_one (X : PowerSeries (ZMod 2)),
      coeff_X_pow_mul']
    have hh := congrArg (Int.cast : ℤ → ZMod 2) (psi_mahler n)
    simp only [P, coeff_mk, Nat.dvd_iff_mod_eq_zero]
    push_cast at hh
    split_ifs at * <;> first | exact hh | omega
  have hs : expand 2 (by decide) P = P ^ 2 := by
    have hv : frobenius (ZMod 2) 2 = RingHom.id _ := by ext; simp
    have hu := MvPowerSeries.map_frobenius_expand 2 (by decide) (f := P)
    rw [hv, MvPowerSeries.map_id] at hu
    exact hu
  rw [hs] at h
  have two : (2 : PowerSeries (ZMod 2)) = 0 := by
    have he := congrArg (C (R := ZMod 2)) (show (2 : ZMod 2) = 0 by decide)
    simpa only [map_ofNat, map_zero] using he
  linear_combination h + (X ^ 3 * P ^ 2) * two

private theorem neg2 (a : ZMod 2) : -a = a := by revert a; decide

private theorem red (n : ℕ) :
    (hm P (n + 1)).det = (hm (1 + X * P) n).det ∧
    (hm (1 + X * P) (n + 1)).det = (hm (X * P) n).det ∧
    (hm (X * P) (n + 2)).det = (hm P n).det := by
  let U : PowerSeries (ZMod 2) := 1 + X + X ^ 2 + X ^ 3 * P
  let V : PowerSeries (ZMod 2) := 1 + X + X ^ 3 * P
  have hv : (1 + X * P) * V = 1 := by
    dsimp [V]
    have two : (2 : PowerSeries (ZMod 2)) = 0 := by
      have he := congrArg (C (R := ZMod 2)) (show (2 : ZMod 2) = 0 by decide)
      simpa only [map_ofNat, map_zero] using he
    linear_combination X * quad + X * two
  have hp : coeff 0 P = 1 := by
    have h := congrArg (constantCoeff (R := ZMod 2)) quad
    simpa [coeff_zero_eq_constantCoeff_apply] using h
  have hu : coeff 0 U = 1 := by simp [U]
  refine ⟨?_, ?_, ?_⟩
  · rw [unit_det hp hu quad]
    congr 1
    ext i j
    simp only [Matrix.of_apply, hm, neg2, U, map_add, coeff_one, coeff_X, coeff_X_pow,
      coeff_X_pow_mul']
    rw [← pow_one (X : PowerSeries (ZMod 2)), coeff_X_pow_mul']
    rw [show i.val + j.val + 2 - 3 = i.val + j.val - 1 by omega]
    split_ifs <;> first | contradiction | omega | simp only [add_zero, zero_add]
  · rw [unit_det (G := V) (by simp) (by simp [V]) hv]
    congr 1
    ext i j
    simp only [Matrix.of_apply, hm, neg2, V, map_add, coeff_one, coeff_X, coeff_X_pow_mul']
    rw [← pow_one (X : PowerSeries (ZMod 2)), coeff_X_pow_mul']
    rw [show i.val + j.val + 2 - 3 = i.val + j.val - 1 by omega]
    split_ifs <;> first | contradiction | omega | simp only [add_zero, zero_add]
  · rw [shift_det hp hu quad, neg2]
    congr 1
    ext i j
    simp [hm, U, coeff_one, coeff_X, coeff_X_pow, coeff_X_pow_mul']

theorem solution (m : ℕ) : Odd (hankel psi m) ↔ m % 4 ≠ 3 := by
  have hc : (hankel psi m : ZMod 2) = (hm P m).det := by
    rw [hankel, Int.cast_det]
    congr 1
    ext i j
    simp [hm, P, coeff_mk]
  rw [← ZMod.intCast_eq_one_iff_odd, hc]
  clear hc
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | _ | _ | m
    · simp
    · rw [(red 0).1]; simp
    · rw [(red 1).1, (red 0).2.1]; simp
    · rw [(red 2).1, (red 1).2.1]; simp [hm, Matrix.det_unique]
    · rw [(red (m + 3)).1, (red (m + 2)).2.1, (red m).2.2]
      exact (ih m (by omega)).trans (by omega)
