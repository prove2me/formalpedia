-- Prove2me | solution 1 for UntelegraphableEnc.theorem_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:57:12.372741+00:00
-- url     : https://prove2.me/submissions/775732b5-ee1c-48c2-8062-302928739bf8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_11.hex_1a.Def_UntelegraphableEnc_HaarScheme
import Theorems.hex_ee.hex_c7.Thm_UntelegraphableEnc_lemma_5

open Matrix MeasureTheory
open scoped ComplexOrder Kronecker

set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

namespace W81t

noncomputable section

open QAdvFew.PoQOracle.Supplement
open UntelegraphableEnc

variable {D : ℕ}

lemma integrable_of_cont {f : Matrix.unitaryGroup (Fin D) ℂ → ℝ} (hf : Continuous f) :
    Integrable f (haarU (Fin D)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- entry of a unitary -/

lemma piKron_mul' {J : Type} [Fintype J] [DecidableEq J] {κ : J → Type} [∀ j, Fintype (κ j)]
    (A B : (j : J) → Matrix (κ j) (κ j) ℂ) :
    piKron A * piKron B = piKron (fun j => A j * B j) := by
  ext x z
  simp only [piKron, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.prod_mul_distrib]


lemma trace_piKron' {J : Type} [Fintype J] [DecidableEq J] {κ : J → Type} [∀ j, Fintype (κ j)]
    (A : (j : J) → Matrix (κ j) (κ j) ℂ) :
    (piKron A).trace = ∏ j, (A j).trace := by
  simp only [Matrix.trace, Matrix.diag, piKron]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]


lemma trace_rank1 {n : ℕ} (P W : Matrix (Fin n) (Fin n) ℂ) (x0 : Fin n) :
    (P * (W * Matrix.single x0 x0 1 * star W)).trace =
      star (fun a => W a x0) ⬝ᵥ (P *ᵥ (fun a => W a x0)) := by
  have h0 : W * Matrix.single x0 x0 1 = Matrix.of (fun b j => if j = x0 then W b x0 else 0) := by
    ext b j
    rw [Matrix.mul_apply, Finset.sum_eq_single x0]
    · by_cases h : j = x0
      · subst h; simp [Matrix.single_apply]
      · simp [Matrix.single_apply, h, Ne.symm h]
    · intro i _ hi; simp [Matrix.single_apply, Ne.symm hi]
    · simp
  have h1 : W * Matrix.single x0 x0 1 * star W = Matrix.of (fun b a => W b x0 * star (W a x0)) := by
    rw [h0]
    ext b a
    simp [Matrix.mul_apply, Matrix.star_apply]
  rw [h1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))


lemma int_abs_le_sqrt {f : Matrix.unitaryGroup (Fin D) ℂ → ℝ} (hf : Continuous f) :
    ∫ U, |f U| ∂(haarU (Fin D)) ≤ Real.sqrt (∫ U, f U ^ 2 ∂(haarU (Fin D))) := by
  set c := ∫ U, |f U| ∂(haarU (Fin D)) with hc
  have hc0 : 0 ≤ c := integral_nonneg (fun U => abs_nonneg _)
  have h0 : 0 ≤ ∫ U, (|f U| - c) ^ 2 ∂(haarU (Fin D)) := integral_nonneg (fun U => sq_nonneg _)
  have hexp : ∀ U, (|f U| - c) ^ 2 = f U ^ 2 + (-2 * c) * |f U| + c ^ 2 := by
    intro U; rw [sub_sq, sq_abs]; ring
  simp only [hexp] at h0
  rw [integral_add (by apply integrable_of_cont; fun_prop) (integrable_const _),
    integral_add (by apply integrable_of_cont; fun_prop) (by apply integrable_of_cont; fun_prop),
    integral_const_mul, integral_const] at h0
  simp only [probReal_univ, smul_eq_mul, one_mul] at h0
  rw [← hc] at h0
  apply Real.le_sqrt_of_sq_le
  nlinarith



lemma two_outcome_bound (c0 c1 q0 q1 : ℂ) (h0 : 0 ≤ q0) (h1 : 0 ≤ q1) (hs : q0 + q1 = 1) :
    (c0 * q0).re + (c1 * q1).re ≤ max c0.re c1.re := by
  obtain ⟨h0r, h0i⟩ := Complex.nonneg_iff.mp h0
  obtain ⟨h1r, h1i⟩ := Complex.nonneg_iff.mp h1
  have hsr := congrArg Complex.re hs
  simp only [Complex.add_re, Complex.one_re] at hsr
  simp only [Complex.mul_re, ← h0i, ← h1i, mul_zero, sub_zero]
  calc c0.re * q0.re + c1.re * q1.re
      ≤ max c0.re c1.re * q0.re + max c0.re c1.re * q1.re :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) h0r)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) h1r)
    _ = max c0.re c1.re := by rw [← mul_add, hsr, mul_one]


lemma max_eq_half (a b : ℝ) : max a b = (a + b) / 2 + |a - b| / 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring



lemma q_nonneg {b : Fin 1 → ℕ} (Pm : (i : Fin 1) → Matrix (Fin (b i)) (Fin (b i)) ℂ)
    (hPm : (Pm 0).PosSemidef) (W : (i : Fin 1) → Matrix (Fin (b i)) (Fin (b i)) ℂ)
    (x : RecvSpace b) :
    0 ≤ (piKron Pm * piKron (fun i => W i * Matrix.single (x i) (x i) 1 * star (W i))).trace := by
  rw [piKron_mul', trace_piKron', Fin.prod_univ_one, trace_rank1]
  exact hPm.dotProduct_mulVec_nonneg _


lemma q_sum {b : Fin 1 → ℕ} (P0 P1 : (i : Fin 1) → Matrix (Fin (b i)) (Fin (b i)) ℂ)
    (hs : P0 0 + P1 0 = 1) (W : (i : Fin 1) → Matrix.unitaryGroup (Fin (b i)) ℂ)
    (x : RecvSpace b) :
    (piKron P0 * piKron (fun i => (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ) * Matrix.single (x i) (x i) 1 *
        star (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ))).trace +
      (piKron P1 * piKron (fun i => (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ) * Matrix.single (x i) (x i) 1 *
        star (W i : Matrix (Fin (b i)) (Fin (b i)) ℂ))).trace = 1 := by
  rw [piKron_mul', piKron_mul', trace_piKron', trace_piKron', Fin.prod_univ_one, Fin.prod_univ_one,
    ← Matrix.trace_add, ← Matrix.add_mul, hs, Matrix.one_mul, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]
  have hu : star (W 0 : Matrix (Fin (b 0)) (Fin (b 0)) ℂ) * (W 0 : Matrix (Fin (b 0)) (Fin (b 0)) ℂ) = 1 :=
    congrArg Subtype.val (Unitary.star_mul_self (W 0))
  rw [hu, Matrix.one_mul]
  simp [Matrix.trace, Matrix.single_apply]




/-! ## Tensor powers -/

lemma tensorPow_mul {X : Type} [Fintype X] [DecidableEq X] (t : ℕ) (A B : Matrix X X ℂ) :
    tensorPow t (A * B) = tensorPow t A * tensorPow t B := by
  ext x z
  simp only [tensorPow, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.prod_mul_distrib]

lemma tensorPow_conjTranspose {X : Type} [Fintype X] (t : ℕ) (A : Matrix X X ℂ) :
    tensorPow t Aᴴ = (tensorPow t A)ᴴ := by
  ext x y
  simp only [tensorPow, Matrix.conjTranspose_apply]
  rw [star_prod]

lemma tensorPow_diagonal {X : Type} [Fintype X] [DecidableEq X] (t : ℕ) (d : X → ℂ) :
    tensorPow t (Matrix.diagonal d) = Matrix.diagonal (fun x => ∏ j, d (x j)) := by
  ext x y
  simp only [tensorPow, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma trace_tensorPow {X : Type} [Fintype X] [DecidableEq X] (t : ℕ) (A : Matrix X X ℂ) :
    (tensorPow t A).trace = A.trace ^ t := by
  have h1 : (tensorPow t A).trace = ∑ x : Fin t → X, ∏ j, A (x j) (x j) := rfl
  have h2 : (∏ _j : Fin t, ∑ a, A a a) = ∑ x : Fin t → X, ∏ j, A (x j) (x j) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [h1, ← h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

lemma trace_psd_conj_nonneg {X : Type} [Fintype X] [DecidableEq X] (P W : Matrix X X ℂ)
    (hP : P.PosSemidef) (lam : X → ℝ) (hlam : ∀ x, 0 ≤ lam x) :
    0 ≤ (P * (W * Matrix.diagonal (fun x => (lam x : ℂ)) * Wᴴ)).trace := by
  have h1 : (P * (W * Matrix.diagonal (fun x => (lam x : ℂ)) * Wᴴ)).trace =
      (Wᴴ * P * W * Matrix.diagonal (fun x => (lam x : ℂ))).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [h1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (hP.conjTranspose_mul_mul_same W).diag_nonneg (by exact_mod_cast hlam x)

/-! ## The plaintext states of `Q_{r,n}` -/

lemma card_block (r n : ℕ) (hr : 1 ≤ r) (m : Fin n) :
    Fintype.card {j : Fin (r * n) // (j : ℕ) / r = (m : ℕ)} = r := by
  have hm := m.2
  have e : {j : Fin (r * n) // (j : ℕ) / r = (m : ℕ)} ≃ Fin r :=
    { toFun := fun j => ⟨(j.1 : ℕ) % r, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨⟨r * m + i, by
          have : r * (m + 1) ≤ r * n := Nat.mul_le_mul_left r (by omega)
          have := i.2; nlinarith⟩, by
          show (r * (m : ℕ) + i) / r = m
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt i.2, add_zero]⟩
      left_inv := fun j => by
        apply Subtype.ext; apply Fin.ext
        show r * (m : ℕ) + (j.1 : ℕ) % r = j.1
        have := Nat.div_add_mod (j.1 : ℕ) r
        rw [j.2] at this; exact this
      right_inv := fun i => by
        apply Fin.ext
        show (r * (m : ℕ) + i) % r = i
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2] }
  rw [Fintype.card_congr e, Fintype.card_fin]

def projM (r n : ℕ) (m : Fin n) : Matrix (Fin (r * n)) (Fin (r * n)) ℂ :=
  Matrix.diagonal (fun j => if (j : ℕ) / r = (m : ℕ) then 1 else 0)

lemma haarSigma_eq_smul (r n : ℕ) (m : Fin n) :
    haarSigma r n m = ((r : ℂ))⁻¹ • projM r n m := by
  ext a b
  simp only [haarSigma, projM, Matrix.smul_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

lemma projM_herm (r n : ℕ) (m : Fin n) : (projM r n m)ᴴ = projM r n m := by
  rw [projM, Matrix.diagonal_conjTranspose]
  congr 1; funext j; simp only [Pi.star_apply]; split_ifs <;> simp

lemma projM_idem (r n : ℕ) (m : Fin n) : projM r n m * projM r n m = projM r n m := by
  rw [projM, Matrix.diagonal_mul_diagonal]
  congr 1; funext j; split_ifs <;> simp

lemma projM_rank (r n : ℕ) (hr : 1 ≤ r) (m : Fin n) : (projM r n m).rank = r := by
  rw [projM, Matrix.rank_diagonal]
  have e : {i : Fin (r * n) // (if (i : ℕ) / r = (m : ℕ) then (1 : ℂ) else 0) ≠ 0} ≃
      {j : Fin (r * n) // (j : ℕ) / r = (m : ℕ)} :=
    Equiv.subtypeEquivRight (fun j => by split_ifs with h <;> simp [h])
  rw [Fintype.card_congr e, card_block r n hr m]

lemma haarSigma_diag (r n : ℕ) (m : Fin n) :
    haarSigma r n m = Matrix.diagonal (fun j : Fin (r * n) =>
      (((if (j : ℕ) / r = (m : ℕ) then (r : ℝ)⁻¹ else 0 : ℝ)) : ℂ)) := by
  rw [haarSigma]; congr 1; funext j; split_ifs <;> simp

lemma trace_haarSigma (r n : ℕ) (hr : 1 ≤ r) (m : Fin n) : (haarSigma r n m).trace = 1 := by
  rw [haarSigma, Matrix.trace_diagonal, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  have hc := card_block r n hr m
  rw [Fintype.card_subtype] at hc
  rw [hc]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  field_simp


lemma tr_nonneg (r n t : ℕ) (P : Matrix (Fin t → Fin (r * n)) (Fin t → Fin (r * n)) ℂ)
    (hP : P.PosSemidef) (U : Matrix.unitaryGroup (Fin (r * n)) ℂ) (m : Fin n) :
    0 ≤ (P * tensorPow t ((U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n m *
      star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace := by
  rw [tensorPow_mul, tensorPow_mul, haarSigma_diag, tensorPow_diagonal, Matrix.star_eq_conjTranspose,
    tensorPow_conjTranspose]
  have h : (fun x : Fin t → Fin (r * n) => ∏ j, (((if ((x j : Fin (r * n)) : ℕ) / r = (m : ℕ)
      then (r : ℝ)⁻¹ else 0 : ℝ)) : ℂ)) =
      fun x => ((∏ j, (if ((x j : Fin (r * n)) : ℕ) / r = (m : ℕ) then (r : ℝ)⁻¹ else 0) : ℝ) : ℂ) := by
    funext x; push_cast; rfl
  rw [h]
  refine trace_psd_conj_nonneg P _ hP _ (fun x => Finset.prod_nonneg (fun j _ => ?_))
  split_ifs
  · positivity
  · exact le_refl 0

lemma tr_sum_one (r n t : ℕ) (hr : 1 ≤ r) {X : Type} [Fintype X]
    (P : X → Matrix (Fin t → Fin (r * n)) (Fin t → Fin (r * n)) ℂ) (hPs : ∑ x, P x = 1)
    (U : Matrix.unitaryGroup (Fin (r * n)) ℂ) (m : Fin n) :
    ∑ x, (P x * tensorPow t ((U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n m *
      star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace.re = 1 := by
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hPs, Matrix.one_mul, trace_tensorPow,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hu : star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) = 1 :=
    congrArg Subtype.val (Unitary.star_mul_self U)
  rw [hu, Matrix.one_mul, trace_haarSigma r n hr m]
  simp

lemma pointwise (r n t : ℕ) (A : AttackData (haarQECM r n) t 1) (m0 m1 : (haarQECM r n).M)
    (h01 : m0 ≠ m1) (hM0 : A.M0 = {m0, m1}) (hpovm : ∀ i k, IsPOVMOn A.M0 (A.P i k))
    (P' : RecvSpace A.b → Matrix (Fin t → (haarQECM r n).ι) (Fin t → (haarQECM r n).ι) ℂ)
    (W : (i : Fin 1) → Matrix.unitaryGroup (Fin (A.b i)) ℂ)
    (hΦ : ∀ ρ, A.Φ ρ = ∑ x : RecvSpace A.b, (P' x * ρ).trace •
      piKron (fun i => (W i : Matrix (Fin (A.b i)) (Fin (A.b i)) ℂ) * Matrix.single (x i) (x i) 1 *
        star (W i : Matrix (Fin (A.b i)) (Fin (A.b i)) ℂ)))
    (U : (haarQECM r n).K) :
    ((A.M0.card : ℝ)⁻¹ * ∑ m ∈ A.M0,
      ((piKron (fun i => A.P i U m) * A.Φ (tensorPow t ((haarQECM r n).σ U m))).trace).re) ≤
      (1 / 2) * ∑ x : RecvSpace A.b,
        max ((P' x * tensorPow t ((haarQECM r n).σ U m0)).trace.re)
            ((P' x * tensorPow t ((haarQECM r n).σ U m1)).trace.re) := by
  have hsum := (hpovm 0 U).2
  have hpsd := (hpovm 0 U).1
  rw [hM0, Finset.sum_pair h01] at hsum
  rw [hM0] at hpsd
  rw [hM0, Finset.card_pair h01, Finset.sum_pair h01]
  simp only [hΦ, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_sum]
  rw [← Finset.sum_add_distrib]
  have h12 : ((2 : ℕ) : ℝ)⁻¹ = 1 / 2 := by norm_num
  rw [h12]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro x _
  apply two_outcome_bound
  · exact q_nonneg _ (hpsd m0 (by simp)) _ x
  · exact q_nonneg _ (hpsd m1 (by simp)) _ x
  · exact q_sum (fun i => A.P i U m0) (fun i => A.P i U m1) hsum W x


lemma mom1 (r n t : ℕ) (hr : 1 ≤ r) (ht : (t : ℝ) ^ 2 ≤ r)
    (P : Matrix (Fin t → Fin (r * n)) (Fin t → Fin (r * n)) ℂ) (hP : P.PosSemidef)
    (hP1 : (1 - P).PosSemidef) (m : Fin n) :
    |∫ U, (P * tensorPow t ((U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n m *
        star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace.re ∂(haarU (Fin (r * n))) -
      P.trace.re / ((r * n : ℕ) : ℝ) ^ t| ≤
      P.trace.re / ((r * n : ℕ) : ℝ) ^ t * (7 * (t : ℝ) ^ 2 / r) := by
  have h5 := (lemma_5).2 (r * n) t r (projM r n m) (projM_herm r n m) (projM_idem r n m)
    (projM_rank r n hr m) ht P hP hP1
  rw [← haarSigma_eq_smul] at h5
  exact h5

lemma trace_submatrix_equiv' {X Y : Type} [Fintype X] [Fintype Y] (N : Matrix X X ℂ) (e : Y ≃ X) :
    (N.submatrix e e).trace = N.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact e.sum_comp (fun z => N z z)

lemma tensorPow_add_eq {X : Type} [Fintype X] (t : ℕ) (M : Matrix X X ℂ) :
    tensorPow (t + t) M = (tensorPow t M ⊗ₖ tensorPow t M).submatrix
      (Fin.appendEquiv (α := X) t t).symm (Fin.appendEquiv (α := X) t t).symm := by
  ext x y
  simp only [tensorPow, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.appendEquiv_symm_apply]
  rw [Fin.prod_univ_add]

lemma sq_trace_eq {X : Type} [Fintype X] [DecidableEq X] (t : ℕ)
    (P : Matrix (Fin t → X) (Fin t → X) ℂ) (M : Matrix X X ℂ)
    (him : (P * tensorPow t M).trace.im = 0) :
    ((P * tensorPow t M).trace.re) ^ 2 =
      (((P ⊗ₖ P).submatrix (Fin.appendEquiv (α := X) t t).symm (Fin.appendEquiv (α := X) t t).symm) *
        tensorPow (t + t) M).trace.re := by
  rw [tensorPow_add_eq, Matrix.submatrix_mul_equiv, trace_submatrix_equiv', ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker]
  rw [Complex.mul_re, him]; ring

lemma mom2 (r n t : ℕ) (hr : 1 ≤ r) (ht : ((t + t : ℕ) : ℝ) ^ 2 ≤ r)
    (P : Matrix (Fin t → Fin (r * n)) (Fin t → Fin (r * n)) ℂ) (hP : P.PosSemidef)
    (hP1 : (1 - P).PosSemidef) (m : Fin n) :
    ∫ U, ((P * tensorPow t ((U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n m *
        star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace.re) ^ 2 ∂(haarU (Fin (r * n))) ≤
      (P.trace.re / ((r * n : ℕ) : ℝ) ^ t) ^ 2 * (1 + 7 * ((t + t : ℕ) : ℝ) ^ 2 / r) := by
  set e := (Fin.appendEquiv (α := Fin (r * n)) t t) with he
  set PP := (P ⊗ₖ P).submatrix e.symm e.symm with hPP
  have hPPpsd : PP.PosSemidef := (hP.kronecker hP).submatrix _
  have hPP1 : (1 - PP).PosSemidef := by
    have h1 : (1 : Matrix (Fin (t + t) → Fin (r * n)) (Fin (t + t) → Fin (r * n)) ℂ) =
        (1 : Matrix ((Fin t → Fin (r * n)) × (Fin t → Fin (r * n)))
          ((Fin t → Fin (r * n)) × (Fin t → Fin (r * n))) ℂ).submatrix e.symm e.symm :=
      (Matrix.submatrix_one_equiv e.symm).symm
    rw [h1, hPP]
    have h3 : (1 : Matrix ((Fin t → Fin (r * n)) × (Fin t → Fin (r * n)))
          ((Fin t → Fin (r * n)) × (Fin t → Fin (r * n))) ℂ).submatrix e.symm e.symm -
        (P ⊗ₖ P).submatrix e.symm e.symm =
        ((1 : Matrix ((Fin t → Fin (r * n)) × (Fin t → Fin (r * n)))
          ((Fin t → Fin (r * n)) × (Fin t → Fin (r * n))) ℂ) - P ⊗ₖ P).submatrix e.symm e.symm := rfl
    rw [h3]
    apply Matrix.PosSemidef.submatrix
    have h2 : (1 : Matrix ((Fin t → Fin (r * n)) × (Fin t → Fin (r * n)))
          ((Fin t → Fin (r * n)) × (Fin t → Fin (r * n))) ℂ) - P ⊗ₖ P =
        (1 - P) ⊗ₖ (1 : Matrix (Fin t → Fin (r * n)) (Fin t → Fin (r * n)) ℂ) + P ⊗ₖ (1 - P) := by
      have ha : (1 - P) ⊗ₖ (1 : Matrix (Fin t → Fin (r * n)) (Fin t → Fin (r * n)) ℂ) =
          (1 : Matrix (Fin t → Fin (r * n)) (Fin t → Fin (r * n)) ℂ) ⊗ₖ
            (1 : Matrix (Fin t → Fin (r * n)) (Fin t → Fin (r * n)) ℂ) -
          P ⊗ₖ (1 : Matrix (Fin t → Fin (r * n)) (Fin t → Fin (r * n)) ℂ) := by
        rw [eq_sub_iff_add_eq, ← Matrix.add_kronecker, sub_add_cancel]
      have hb : P ⊗ₖ (1 - P) = P ⊗ₖ (1 : Matrix (Fin t → Fin (r * n)) (Fin t → Fin (r * n)) ℂ) -
          P ⊗ₖ P := by
        rw [eq_sub_iff_add_eq, ← Matrix.kronecker_add, sub_add_cancel]
      rw [ha, hb, Matrix.one_kronecker_one]
      abel
    rw [h2]
    exact (hP1.kronecker Matrix.PosSemidef.one).add (hP.kronecker hP1)
  have h5 := mom1 r n (t + t) hr ht PP hPPpsd hPP1 m
  have htrPP : PP.trace.re = (P.trace.re) ^ 2 := by
    rw [hPP, trace_submatrix_equiv', Matrix.trace_kronecker, Complex.mul_re]
    have := (Complex.nonneg_iff.mp hP.trace_nonneg).2
    rw [← this]; ring
  have hpt : ∀ U : Matrix.unitaryGroup (Fin (r * n)) ℂ,
      ((P * tensorPow t ((U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n m *
        star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace.re) ^ 2 =
      (PP * tensorPow (t + t) ((U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n m *
        star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace.re := by
    intro U
    apply sq_trace_eq
    exact ((Complex.nonneg_iff.mp (tr_nonneg r n t P hP U m)).2).symm
  simp only [hpt]
  rw [htrPP] at h5
  have hd : ((r * n : ℕ) : ℝ) ^ (t + t) = (((r * n : ℕ) : ℝ) ^ t) ^ 2 := by
    rw [← pow_mul, mul_two]
  rw [hd] at h5
  have := (abs_le.mp h5).2
  rw [div_pow]
  nlinarith [this]


lemma cont_tp (r n t : ℕ) (P : Matrix (Fin t → Fin (r * n)) (Fin t → Fin (r * n)) ℂ) (m : Fin n) :
    Continuous fun U : Matrix.unitaryGroup (Fin (r * n)) ℂ =>
      (P * tensorPow t ((U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n m *
        star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace.re := by
  have hc : Continuous fun U : Matrix.unitaryGroup (Fin (r * n)) ℂ =>
      tensorPow t ((U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n m *
        star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ)) := by
    apply continuous_pi; intro x; apply continuous_pi; intro y
    simp only [tensorPow]
    apply continuous_finsetProd
    intro j _
    fun_prop
  exact Complex.continuous_re.comp ((continuous_const.matrix_mul hc).matrix_trace)

lemma dev_bound (r n t : ℕ) (hr : 1 ≤ r) (ht2 : ((t + t : ℕ) : ℝ) ^ 2 ≤ r)
    (P : Matrix (Fin t → Fin (r * n)) (Fin t → Fin (r * n)) ℂ) (hP : P.PosSemidef)
    (hP1 : (1 - P).PosSemidef) (m : Fin n) :
    ∫ U, |(P * tensorPow t ((U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n m *
        star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace.re -
        P.trace.re / ((r * n : ℕ) : ℝ) ^ t| ∂(haarU (Fin (r * n))) ≤
      Real.sqrt 42 * t * (P.trace.re / ((r * n : ℕ) : ℝ) ^ t) / Real.sqrt r := by
  set τ := P.trace.re / ((r * n : ℕ) : ℝ) ^ t with hτ
  set a : Matrix.unitaryGroup (Fin (r * n)) ℂ → ℝ := fun U =>
    (P * tensorPow t ((U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n m *
        star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace.re with ha
  have ca : Continuous a := cont_tp r n t P m
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hτ0 : 0 ≤ τ := by
    have := (Complex.nonneg_iff.mp hP.trace_nonneg).1
    positivity
  have ht1 : (t : ℝ) ^ 2 ≤ r := by
    have : (t : ℝ) ^ 2 ≤ ((t + t : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    linarith
  have h1 := mom1 r n t hr ht1 P hP hP1 m
  have h2 := mom2 r n t hr ht2 P hP hP1 m
  rw [← hτ] at h1 h2
  have h1' := (abs_le.mp h1).1
  have hj := int_abs_le_sqrt (f := fun U => a U - τ) (ca.sub continuous_const)
  beta_reduce at hj
  refine hj.trans ?_
  have hexp : ∀ U, (a U - τ) ^ 2 = a U ^ 2 + (-2 * τ) * a U + τ ^ 2 := fun U => by ring
  simp only [hexp]
  rw [integral_add (by apply integrable_of_cont; fun_prop) (integrable_const _),
    integral_add (by apply integrable_of_cont; fun_prop) (by apply integrable_of_cont; fun_prop),
    integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  have hb : ∫ U, a U ^ 2 ∂(haarU (Fin (r * n))) + -2 * τ * ∫ U, a U ∂(haarU (Fin (r * n))) + τ ^ 2 ≤
      42 * (t : ℝ) ^ 2 * τ ^ 2 / r := by
    have e1 : ((t + t : ℕ) : ℝ) ^ 2 = 4 * (t : ℝ) ^ 2 := by push_cast; ring
    rw [e1] at h2
    have h1'' : τ * (1 - 7 * (t : ℝ) ^ 2 / r) ≤ ∫ U, a U ∂(haarU (Fin (r * n))) := by
      nlinarith [h1']
    have : -2 * τ * ∫ U, a U ∂(haarU (Fin (r * n))) ≤ -2 * τ * (τ * (1 - 7 * (t : ℝ) ^ 2 / r)) := by
      nlinarith [h1'', hτ0]
    have e2 : τ ^ 2 * (1 + 7 * (4 * (t : ℝ) ^ 2) / r) + -2 * τ * (τ * (1 - 7 * (t : ℝ) ^ 2 / r)) + τ ^ 2 =
        42 * (t : ℝ) ^ 2 * τ ^ 2 / r := by field_simp; ring
    linarith
  calc Real.sqrt (∫ U, a U ^ 2 ∂(haarU (Fin (r * n))) + -2 * τ * ∫ U, a U ∂(haarU (Fin (r * n))) +
        τ ^ 2)
      ≤ Real.sqrt (42 * (t : ℝ) ^ 2 * τ ^ 2 / r) := Real.sqrt_le_sqrt hb
    _ = Real.sqrt 42 * t * τ / Real.sqrt r := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity), Real.sqrt_sq hτ0]


lemma attack_bound4 (r n t : ℕ) (hr : 1 ≤ r) (A : AttackData (haarQECM r n) t 1)
    (hA : IsCloningAttack 2 measChannels A) :
    cloningProb A ≤ 1 / 2 + 7 * (t : ℝ) / Real.sqrt r := by
  obtain ⟨hcard, hpovm, -, -, hF⟩ := hA
  obtain ⟨P', W, hP', hΦ⟩ := hF
  obtain ⟨m0, m1, h01, hM0⟩ := Finset.card_eq_two.mp hcard
  let P'' : RecvSpace A.b → Matrix (Fin t → Fin (r * n)) (Fin t → Fin (r * n)) ℂ := fun x => P' x
  have hP''1 : ∀ x, (P'' x).PosSemidef := fun x => hP'.1 x
  have hP''2 : ∑ x, P'' x = 1 := hP'.2
  have hP''c : ∀ x, (1 - P'' x).PosSemidef := by
    intro x
    have h : 1 - P'' x = ∑ y ∈ Finset.univ.erase x, P'' y := by
      rw [← hP''2, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]; abel
    rw [h]; exact Matrix.posSemidef_sum _ (fun y _ => hP''1 y)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
  set a : RecvSpace A.b → Matrix.unitaryGroup (Fin (r * n)) ℂ → ℝ := fun x U =>
    (P'' x * tensorPow t ((U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n m0 *
        star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace.re with ha
  set b : RecvSpace A.b → Matrix.unitaryGroup (Fin (r * n)) ℂ → ℝ := fun x U =>
    (P'' x * tensorPow t ((U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n m1 *
        star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace.re with hb
  have ca : ∀ x, Continuous (a x) := fun x => cont_tp r n t (P'' x) m0
  have cb : ∀ x, Continuous (b x) := fun x => cont_tp r n t (P'' x) m1
  have ha0 : ∀ x U, 0 ≤ a x U := fun x U =>
    (Complex.nonneg_iff.mp (tr_nonneg r n t (P'' x) (hP''1 x) U m0)).1
  have hb0 : ∀ x U, 0 ≤ b x U := fun x U =>
    (Complex.nonneg_iff.mp (tr_nonneg r n t (P'' x) (hP''1 x) U m1)).1
  have hsa : ∀ U, ∑ x, a x U = 1 := fun U => tr_sum_one r n t hr P'' hP''2 U m0
  have hsb : ∀ U, ∑ x, b x U = 1 := fun U => tr_sum_one r n t hr P'' hP''2 U m1
  have hpt : ∀ U : Matrix.unitaryGroup (Fin (r * n)) ℂ,
      ((A.M0.card : ℝ)⁻¹ * ∑ m ∈ A.M0,
        ((piKron (fun i => A.P i U m) * A.Φ (tensorPow t ((haarQECM r n).σ U m))).trace).re) ≤
        (1 / 2) * ∑ x, max (a x U) (b x U) :=
    fun U => pointwise r n t A m0 m1 h01 hM0 hpovm P' W hΦ U
  have hG : ∀ U, (1 / 2 : ℝ) * ∑ x, max (a x U) (b x U) =
      1 / 2 + (1 / 4) * ∑ x, |a x U - b x U| := by
    intro U
    simp only [max_eq_half, Finset.sum_add_distrib, ← Finset.sum_div, hsa, hsb]
    ring
  have hpos : (0 : ℝ) ≤ 1 / 2 + 7 * (t : ℝ) / Real.sqrt r := by positivity
  show ∫ U : Matrix.unitaryGroup (Fin (r * n)) ℂ, ((A.M0.card : ℝ)⁻¹ * ∑ m ∈ A.M0,
      ((piKron (fun i => A.P i U m) * A.Φ (tensorPow t ((haarQECM r n).σ U m))).trace).re)
      ∂(haarU (Fin (r * n))) ≤ _
  by_cases hint : Integrable (fun U : Matrix.unitaryGroup (Fin (r * n)) ℂ =>
      ((A.M0.card : ℝ)⁻¹ * ∑ m ∈ A.M0,
        ((piKron (fun i => A.P i U m) * A.Φ (tensorPow t ((haarQECM r n).σ U m))).trace).re))
      (haarU (Fin (r * n)))
  swap
  · rw [integral_undef hint]; exact hpos
  by_cases htt : ((t + t : ℕ) : ℝ) ^ 2 ≤ r
  · -- main case
    have hint2 : Integrable (fun U => (1 / 2 : ℝ) + (1 / 4) * ∑ x, |a x U - b x U|)
        (haarU (Fin (r * n))) := by
      apply integrable_of_cont
      have : ∀ x, Continuous fun U => |a x U - b x U| := fun x => ((ca x).sub (cb x)).abs
      fun_prop
    refine (integral_mono hint hint2 (fun U => (hpt U).trans (le_of_eq (hG U)))).trans ?_
    rw [integral_add (integrable_const _) (by
        apply integrable_of_cont
        have : ∀ x, Continuous fun U => |a x U - b x U| := fun x => ((ca x).sub (cb x)).abs
        fun_prop),
      integral_const, integral_const_mul,
      integral_finsetSum (f := fun x U => |a x U - b x U|) _
        (fun x _ => integrable_of_cont ((ca x).sub (cb x)).abs)]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    set τ : RecvSpace A.b → ℝ := fun x => (P'' x).trace.re / ((r * n : ℕ) : ℝ) ^ t with hτ
    have hdev : ∀ x, ∫ U, |a x U - b x U| ∂(haarU (Fin (r * n))) ≤
        2 * (Real.sqrt 42 * t * τ x / Real.sqrt r) := by
      intro x
      have h1 := dev_bound r n t hr htt (P'' x) (hP''1 x) (hP''c x) m0
      have h2 := dev_bound r n t hr htt (P'' x) (hP''1 x) (hP''c x) m1
      have hle : ∫ U, |a x U - b x U| ∂(haarU (Fin (r * n))) ≤
          ∫ U, (|a x U - τ x| + |b x U - τ x|) ∂(haarU (Fin (r * n))) := by
        apply integral_mono (integrable_of_cont ((ca x).sub (cb x)).abs)
          (integrable_of_cont ((((ca x).sub continuous_const).abs).add
            (((cb x).sub continuous_const).abs)))
        intro U
        have := abs_sub_le (a x U) (τ x) (b x U)
        rw [abs_sub_comm (τ x) (b x U)] at this
        exact this
      rw [integral_add (f := fun U => |a x U - τ x|) (g := fun U => |b x U - τ x|)
        (integrable_of_cont (((ca x).sub continuous_const).abs))
        (integrable_of_cont (((cb x).sub continuous_const).abs))] at hle
      have h1' : ∫ U, |a x U - τ x| ∂(haarU (Fin (r * n))) ≤ Real.sqrt 42 * t * τ x / Real.sqrt r := h1
      have h2' : ∫ U, |b x U - τ x| ∂(haarU (Fin (r * n))) ≤ Real.sqrt 42 * t * τ x / Real.sqrt r := h2
      linarith
    have hτsum : ∑ x, τ x = 1 := by
      simp only [hτ]
      rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, hP''2, Matrix.trace_one,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      have : (0 : ℝ) < ((r * n : ℕ) : ℝ) ^ t := by
        have : 0 < r * n := by
          have : 0 < n := by
            by_contra h0
            have : n = 0 := by omega
            subst this
            exact absurd m0.2 (by simp)
          positivity
        positivity
      rw [Complex.natCast_re, Nat.cast_pow]
      exact div_self (ne_of_gt this)
    have hsum : ∑ x, ∫ U, |a x U - b x U| ∂(haarU (Fin (r * n))) ≤
        2 * (Real.sqrt 42 * t / Real.sqrt r) := by
      refine (Finset.sum_le_sum (fun x _ => hdev x)).trans (le_of_eq ?_)
      have : ∀ x, 2 * (Real.sqrt 42 * t * τ x / Real.sqrt r) = 2 * (Real.sqrt 42 * t / Real.sqrt r) * τ x :=
        fun x => by ring
      simp only [this]
      rw [← Finset.mul_sum, hτsum, mul_one]
    have h42 : Real.sqrt 42 ≤ 14 := by
      rw [show (14 : ℝ) = Real.sqrt (14 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have : 1 / 4 * (2 * (Real.sqrt 42 * t / Real.sqrt r)) ≤ 7 * (t : ℝ) / Real.sqrt r := by
      rw [show 1 / 4 * (2 * (Real.sqrt 42 * t / Real.sqrt r)) = (Real.sqrt 42 / 2) * t / Real.sqrt r by ring]
      apply div_le_div_of_nonneg_right _ hsr.le
      nlinarith
    nlinarith
  · -- trivial case
    push Not at htt
    have hle1 : ∀ U, ((A.M0.card : ℝ)⁻¹ * ∑ m ∈ A.M0,
        ((piKron (fun i => A.P i U m) * A.Φ (tensorPow t ((haarQECM r n).σ U m))).trace).re) ≤ 1 := by
      intro U
      refine (hpt U).trans ?_
      have : ∀ x, max (a x U) (b x U) ≤ a x U + b x U := fun x =>
        max_le (by linarith [hb0 x U]) (by linarith [ha0 x U])
      calc (1 / 2 : ℝ) * ∑ x, max (a x U) (b x U) ≤ (1 / 2) * ∑ x, (a x U + b x U) := by
            gcongr with x; exact this x
        _ = 1 := by
          have h1 := hsa U; have h2 := hsb U
          rw [Finset.sum_add_distrib]; linarith
    refine (integral_mono hint (integrable_const 1) hle1).trans ?_
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h2t : Real.sqrt r < 2 * t := by
      rw [show (2 : ℝ) * t = Real.sqrt ((2 * t) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      apply Real.sqrt_lt_sqrt hrpos.le
      push_cast at htt; nlinarith
    have : (1 : ℝ) / 2 ≤ 7 * (t : ℝ) / Real.sqrt r := by
      rw [le_div_iff₀ hsr]; nlinarith
    linarith


lemma value_bound4 (r n t : ℕ) (hr : 1 ≤ r) :
    cloningValue (haarQECM r n) 2 t 1 measChannels ≤ 1 / 2 + 7 * (t : ℝ) / Real.sqrt r := by
  unfold cloningValue
  exact Real.iSup_le (fun A => attack_bound4 r n t hr A.1 A.2) (by positivity)

lemma negligible_eta4 (t : ℕ) : Negligible (fun l : ℕ => 7 * (t : ℝ) / Real.sqrt ((2 : ℝ) ^ l)) := by
  intro c
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (2 * c) (r := (2 : ℝ)) (by norm_num)
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (49 * (t : ℝ) ^ 2 + 1) by positivity))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N 1, fun l hl => ?_⟩
  have hlN : N ≤ l := le_trans (le_max_left _ _) hl
  have hl1 : 1 ≤ l := le_trans (le_max_right _ _) hl
  have h1 := hN l hlN
  have h2pos : (0 : ℝ) < 2 ^ l := by positivity
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hlc : (0 : ℝ) < (l : ℝ) ^ c := by positivity
  have hsq : 0 < Real.sqrt ((2 : ℝ) ^ l) := Real.sqrt_pos.mpr h2pos
  have hmain : 49 * (t : ℝ) ^ 2 * (l : ℝ) ^ (2 * c) < 2 ^ l := by
    rw [div_lt_div_iff₀ h2pos (by positivity), one_mul] at h1
    have : 0 ≤ (l : ℝ) ^ (2 * c) := by positivity
    nlinarith
  have hlt : 7 * (t : ℝ) * (l : ℝ) ^ c < Real.sqrt ((2 : ℝ) ^ l) := by
    apply Real.lt_sqrt_of_sq_lt
    calc (7 * (t : ℝ) * (l : ℝ) ^ c) ^ 2 = 49 * (t : ℝ) ^ 2 * (l : ℝ) ^ (2 * c) := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm c 2]; ring
      _ < 2 ^ l := hmain
  rw [abs_of_nonneg (by positivity), div_lt_div_iff₀ hsq hlc, one_mul]
  exact hlt

end

end W81t

open UntelegraphableEnc in
theorem solution :
    (∀ r n t : ℕ, 1 ≤ r → 2 ≤ n →
      cloningValue (haarQECM r n) 2 t 1 measChannels ≤ 1 / 2 + 7 * (t : ℝ) / Real.sqrt r) ∧
    (∀ n t : ℕ, 2 ≤ n → ∃ η : ℕ → ℝ, Negligible η ∧
      ∀ l : ℕ, cloningValue (haarQECM (2 ^ l) n) 2 t 1 measChannels ≤ 1 / 2 + η l) := by
  refine ⟨fun r n t hr _ => W81t.value_bound4 r n t hr, fun n t _ => ?_⟩
  refine ⟨fun l => 7 * (t : ℝ) / Real.sqrt ((2 : ℝ) ^ l), W81t.negligible_eta4 t, fun l => ?_⟩
  have h := W81t.value_bound4 (2 ^ l) n t (Nat.one_le_two_pow)
  push_cast at h
  exact h
