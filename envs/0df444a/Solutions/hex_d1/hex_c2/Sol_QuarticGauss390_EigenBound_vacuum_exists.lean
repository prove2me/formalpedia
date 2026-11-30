-- Prove2me | solution 1 for QuarticGauss390.EigenBound.vacuum_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:05:25.923961+00:00
-- url     : https://prove2.me/submissions/78c24dc3-d4bc-4dc5-98f3-350fcd09aea3

import Mathlib
import Definitions.hex_e4.hex_8a.Def_QuarticGauss390_EigenBound_CAR
import Definitions.hex_f5.hex_a3.Def_QuarticGauss390_EigenBound_Gaussian

open Matrix

namespace QG390Vac
open QuarticGauss390.EigenBound

lemma orth_mul_transpose {m : ℕ} {O : Matrix (Fin m) (Fin m) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin m) ℝ) : O * Oᵀ = 1 := by
  have := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).1 hO
  simpa [star_eq_conjTranspose] using this

lemma rot_herm {n : ℕ} (C : CAR n) (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (a : Fin (2 * n)) :
    (rotMajorana C O a).IsHermitian := by
  unfold rotMajorana
  unfold Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_smul, (C.herm i).eq]
  simp

lemma rot_anticomm {n : ℕ} (C : CAR n) (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) (a b : Fin (2 * n)) :
    rotMajorana C O a * rotMajorana C O b + rotMajorana C O b * rotMajorana C O a =
      if a = b then (2 : ℂ) • (1 : Op n) else 0 := by
  unfold rotMajorana
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  have key : (∑ x, ∑ y, ((O a y : ℂ) * (O b x : ℂ)) • (C.c y * C.c x)) +
      (∑ x, ∑ y, ((O b y : ℂ) * (O a x : ℂ)) • (C.c y * C.c x)) =
      ∑ i, ∑ j, ((O a i : ℂ) * (O b j : ℂ)) • (C.c i * C.c j + C.c j * C.c i) := by
    simp only [smul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
  refine key.trans ?_
  have h2 : ∀ i, (∑ j, ((O a i : ℂ) * (O b j : ℂ)) • (C.c i * C.c j + C.c j * C.c i)) =
      ((O a i : ℂ) * (O b i : ℂ) * 2) • (1 : Op n) := by
    intro i
    simp only [C.anticomm i, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      smul_smul]
  rw [Finset.sum_congr rfl (fun i _ => h2 i), ← Finset.sum_smul]
  have hOO := congrFun (congrFun (orth_mul_transpose hO) a) b
  simp only [mul_apply, transpose_apply, one_apply] at hOO
  have : (∑ i, (O a i : ℂ) * (O b i : ℂ) * 2) = if a = b then 2 else 0 := by
    rw [← Finset.sum_mul]
    have : (∑ i, (O a i : ℂ) * (O b i : ℂ)) = ((∑ i, O a i * O b i : ℝ) : ℂ) := by push_cast; rfl
    rw [this, hOO]; split_ifs <;> simp
  rw [this]; split_ifs <;> simp

/-- The rotated Majoranas `c̃_a = ∑ O_ai c_i` of an orthogonal `O` form a CAR system. -/
noncomputable def rotCAR {n : ℕ} (C : CAR n) (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) : CAR n where
  c := rotMajorana C O
  herm := rot_herm C O
  anticomm := rot_anticomm C O hO

lemma rotCAR_c {n : ℕ} (C : CAR n) (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) (a : Fin (2 * n)) :
    (rotCAR C O hO).c a = rotMajorana C O a := rfl

end QG390Vac

namespace QG390Vac
open QuarticGauss390.EigenBound

variable {n : ℕ}

lemma c_sq (D : CAR n) (i : Fin (2 * n)) : D.c i * D.c i = 1 := by
  have h := D.anticomm i i
  rw [if_pos rfl, ← two_smul ℂ (D.c i * D.c i)] at h
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  exact smul_right_injective _ h2 h

lemma c_anti (D : CAR n) {i j : Fin (2 * n)} (h : i ≠ j) :
    D.c i * D.c j = -(D.c j * D.c i) := by
  have := D.anticomm i j
  rw [if_neg h] at this
  exact eq_neg_of_add_eq_zero_left this

lemma c_comm_pair (D : CAR n) {m e o : Fin (2 * n)} (he : m ≠ e) (ho : m ≠ o) :
    D.c m * (D.c e * D.c o) = (D.c e * D.c o) * D.c m := by
  rw [← mul_assoc, c_anti D he, neg_mul, mul_assoc, c_anti D ho, mul_neg, neg_neg, mul_assoc]

/-- annihilator `a_j` of a CAR system -/
noncomputable def aj (D : CAR n) (j : Fin n) : Op n :=
  (1 / 2 : ℂ) • (D.c (evenIdx j) + Complex.I • D.c (oddIdx j))

/-- projector `P_j = a_j a_j† = (1 - i c_{2j} c_{2j+1})/2` -/
noncomputable def Pj (D : CAR n) (j : Fin n) : Op n :=
  (1 / 2 : ℂ) • (1 - Complex.I • (D.c (evenIdx j) * D.c (oddIdx j)))

lemma eo_ne (j : Fin n) : evenIdx j ≠ oddIdx j := by
  intro h; have := congrArg Fin.val h; simp [evenIdx, oddIdx] at this

lemma aj_Pj (D : CAR n) (j : Fin n) : aj D j * Pj D j = 0 := by
  unfold aj Pj
  set e := D.c (evenIdx j)
  set o := D.c (oddIdx j)
  have hee : e * e = 1 := c_sq D _
  have hoo : o * o = 1 := c_sq D _
  have heo : o * e = -(e * o) := c_anti D (eo_ne j).symm
  rw [smul_mul_smul_comm]
  have : (e + Complex.I • o) * (1 - Complex.I • (e * o)) = 0 := by
    have h1 : (e + Complex.I • o) * (1 - Complex.I • (e * o)) =
        e + Complex.I • o - Complex.I • (e * e * o) - (Complex.I * Complex.I) • (o * e * o) := by
      simp only [mul_sub, add_mul, mul_one, mul_smul_comm, smul_mul_assoc,
        mul_assoc, smul_add, smul_smul]
      abel
    rw [h1, hee, heo, Complex.I_mul_I]
    have : -(e * o) * o = -e := by rw [neg_mul, mul_assoc, hoo, mul_one]
    rw [this]
    simp only [one_mul, neg_smul, one_smul, neg_neg, smul_neg]
    abel
  rw [this, smul_zero]

/-- partial products `P_0 ⋯ P_{k-1}` -/
noncomputable def Pk (D : CAR n) : ℕ → Op n
  | 0 => 1
  | k + 1 => Pk D k * (if h : k < n then Pj D ⟨k, h⟩ else 1)

lemma comm_Pk (D : CAR n) (k : ℕ) (m : Fin (2 * n)) (hm : 2 * k ≤ m.val) :
    D.c m * Pk D k = Pk D k * D.c m := by
  induction k with
  | zero => simp [Pk]
  | succ k ih =>
    simp only [Pk]
    rw [← mul_assoc, ih (by omega), mul_assoc, mul_assoc]
    congr 1
    split_ifs with h
    · unfold Pj
      rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm,
        smul_mul_assoc, c_comm_pair D]
      · intro he; have := congrArg Fin.val he; simp [evenIdx] at this; omega
      · intro he; have := congrArg Fin.val he; simp [oddIdx] at this; omega
    · simp

lemma aj_Pk (D : CAR n) (k : ℕ) (hk : k ≤ n) (j : Fin n) (hj : j.val < k) :
    aj D j * Pk D k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [Pk, dif_pos (show k < n by omega)]
    rcases Nat.lt_or_ge j.val k with h | h
    · rw [← mul_assoc, ih (by omega) h, zero_mul]
    · have hkn : k < n := by omega
      have hjk : j = ⟨k, hkn⟩ := Fin.ext (by simp; omega)
      rw [hjk]
      have hc : aj D ⟨k, by omega⟩ * Pk D k = Pk D k * aj D ⟨k, by omega⟩ := by
        unfold aj
        rw [mul_smul_comm, smul_mul_assoc, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          comm_Pk D k _ (by simp [evenIdx]), comm_Pk D k _ (by simp [oddIdx])]
      rw [← mul_assoc, hc, mul_assoc, aj_Pj, mul_zero]

lemma trace_comm_anti (D : CAR n) (X : Op n) (e o : Fin (2 * n)) (heo : e ≠ o)
    (hX : D.c e * X = X * D.c e) : (X * (D.c e * D.c o)).trace = 0 := by
  set Y := X * (D.c e * D.c o)
  have h1 : D.c e * Y * D.c e = -Y := by
    simp only [Y]
    rw [← mul_assoc, hX, mul_assoc, mul_assoc, mul_assoc, c_anti D heo.symm, mul_neg,
      ← mul_assoc (D.c e) (D.c e), c_sq, one_mul]
    simp only [mul_neg, Y]
  have h2 : (D.c e * Y * D.c e).trace = Y.trace := by
    rw [trace_mul_comm, ← mul_assoc, c_sq, one_mul]
  rw [h1, trace_neg] at h2
  have : (2 : ℂ) * Y.trace = 0 := by linear_combination -h2
  simpa using this

lemma trace_Pk (D : CAR n) (k : ℕ) (hk : k ≤ n) :
    (Pk D k).trace = (2 : ℂ) ^ n * ((1 / 2 : ℂ) ^ k) := by
  induction k with
  | zero =>
    simp [Pk, trace_one, Fintype.card_fun, Fintype.card_fin]
  | succ k ih =>
    simp only [Pk, dif_pos (show k < n by omega), Pj]
    rw [mul_smul_comm, trace_smul, mul_sub, mul_one, trace_sub, mul_smul_comm, trace_smul,
      trace_comm_anti D _ _ _ (eo_ne _) (comm_Pk D k _ (by simp [evenIdx])), ih (by omega)]
    simp [pow_succ]
    ring

theorem vacuum_of_CAR (D : CAR n) :
    ∃ g : Vec n, IsState g ∧ ∀ j : Fin n, aj D j *ᵥ g = 0 := by
  have htr := trace_Pk D n le_rfl
  have hne : Pk D n ≠ 0 := by
    intro h
    rw [h, trace_zero] at htr
    have : (2 : ℂ) ^ n * (1 / 2 : ℂ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    rw [this] at htr; exact zero_ne_one htr
  obtain ⟨v, hv⟩ : ∃ v : Vec n, Pk D n *ᵥ v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    ext r i
    have := congrFun (hcon (Pi.single i 1)) r
    simpa [mulVec_single_one] using this
  set w := Pk D n *ᵥ v
  have hann : ∀ j : Fin n, aj D j *ᵥ w = 0 := by
    intro j
    simp only [w, mulVec_mulVec, aj_Pk D n le_rfl j j.isLt, zero_mulVec]
  set r : ℝ := ∑ i, ‖w i‖ ^ 2
  have hs : star w ⬝ᵥ w = (r : ℂ) := by
    simp only [r, dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show star (w i) = (starRingEnd ℂ) (w i) from rfl, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hr : 0 < r := by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hv (funext hcon)
    exact lt_of_lt_of_le (by positivity)
      (Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i))
  refine ⟨((Real.sqrt r)⁻¹ : ℂ) • w, ?_, ?_⟩
  · unfold IsState
    rw [star_smul, smul_dotProduct, dotProduct_smul, hs, smul_eq_mul, smul_eq_mul]
    have hsq : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt hr.le
    have hpos : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
    rw [show star ((Real.sqrt r : ℂ)⁻¹) = ((Real.sqrt r : ℂ)⁻¹) by
      rw [star_inv₀]; simp]
    have hc : ((Real.sqrt r : ℂ)) ^ 2 = (r : ℂ) := by exact_mod_cast hsq
    have hpc : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast hpos
    rw [← hc]
    field_simp
  · intro j
    rw [mulVec_smul, hann j, smul_zero]

end QG390Vac

open QuarticGauss390.EigenBound QG390Vac in
theorem solution {n : ℕ} (C : CAR n) (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) :
    ∃ g : Vec n, IsState g ∧ ∀ j : Fin n, rotAnnihilation C O j *ᵥ g = 0 := by
  obtain ⟨g, hg, hann⟩ := vacuum_of_CAR (rotCAR C O hO)
  exact ⟨g, hg, fun j => hann j⟩
