-- Prove2me | solution 1 for UntelegraphableEnc.theorem_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:14:52.54228+00:00
-- url     : https://prove2.me/submissions/fbb43c1d-8a77-4c07-b80d-d4ce3398c615
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_11.hex_1a.Def_UntelegraphableEnc_HaarScheme
import Definitions.hex_7f.hex_4f.Def_UntelegraphableEnc_Collusion
import Theorems.hex_73.hex_a8.Thm_UntelegraphableEnc_lemma_6

open Matrix MeasureTheory
open scoped ComplexOrder Kronecker

set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

namespace W81s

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



/-! ## Facts for Lemma 6 -/

lemma haarSigma_density (r n : ℕ) (hr : 1 ≤ r) (m : Fin n) : IsDensity (haarSigma r n m) := by
  refine ⟨?_, trace_haarSigma r n hr m⟩
  rw [haarSigma_diag]
  apply Matrix.PosSemidef.diagonal
  intro j
  simp only [Pi.zero_apply]
  split_ifs
  · have : (0 : ℝ) ≤ (r : ℝ)⁻¹ := by positivity
    exact_mod_cast this
  · simp

lemma haarSigma_orth (r n : ℕ) (i j : Fin n) (hij : i ≠ j) : haarSigma r n i * haarSigma r n j = 0 := by
  rw [haarSigma, haarSigma, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1; funext a
  have : ¬ ((a : ℕ) / r = (i : ℕ) ∧ (a : ℕ) / r = (j : ℕ)) := by
    rintro ⟨h1, h2⟩; exact hij (Fin.ext (h1.symm.trans h2))
  by_cases h1 : (a : ℕ) / r = (i : ℕ)
  · have h2 : ¬ (a : ℕ) / r = (j : ℕ) := fun h2 => this ⟨h1, h2⟩
    rw [if_pos h1, if_neg h2, mul_zero]
  · rw [if_neg h1, zero_mul]

section
open scoped Matrix.Norms.L2Operator

lemma opNorm_haarSigma (r n : ℕ) (hr : 1 ≤ r) (m : Fin n) : opNorm (haarSigma r n m) ≤ 1 / r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have h1 : opNorm (haarSigma r n m) = ‖haarSigma r n m‖ := by
    rw [opNorm, Matrix.l2_opNorm_def]; rfl
  rw [h1, haarSigma, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  split_ifs
  · simp [abs_of_pos hr0]
  · simp
end

lemma piKron_conjTranspose' {J : Type} [Fintype J] {X : Type} [Fintype X]
    (A : J → Matrix X X ℂ) : piKron (fun j => (A j)ᴴ) = (piKron A)ᴴ := by
  ext x y
  simp only [piKron, Matrix.conjTranspose_apply]
  rw [star_prod]

lemma piKron_diagonal' {J : Type} [Fintype J] {X : Type} [Fintype X] [DecidableEq X]
    (d : J → X → ℂ) :
    piKron (fun j => Matrix.diagonal (d j)) = Matrix.diagonal (fun x => ∏ j, d j (x j)) := by
  ext x y
  simp only [piKron, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma tr_nonneg_gen (r n N : ℕ) (f : Fin N → Fin n)
    (P : Matrix (Fin N → Fin (r * n)) (Fin N → Fin (r * n)) ℂ)
    (hP : P.PosSemidef) (U : Matrix.unitaryGroup (Fin (r * n)) ℂ) :
    0 ≤ (P * piKron (fun j => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n (f j) *
      star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace := by
  have e1 : piKron (fun j => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n (f j) *
      star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ)) =
      piKron (fun _ : Fin N => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ)) *
        piKron (fun j => haarSigma r n (f j)) *
        (piKron (fun _ : Fin N => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ)))ᴴ := by
    rw [← piKron_conjTranspose', piKron_mul', piKron_mul']
    rfl
  rw [e1]
  simp only [haarSigma_diag]
  rw [piKron_diagonal']
  have h : (fun x : Fin N → Fin (r * n) => ∏ j, (((if ((x j : Fin (r * n)) : ℕ) / r = ((f j : Fin n) : ℕ)
      then (r : ℝ)⁻¹ else 0 : ℝ)) : ℂ)) =
      fun x => ((∏ j, (if ((x j : Fin (r * n)) : ℕ) / r = ((f j : Fin n) : ℕ) then (r : ℝ)⁻¹ else 0) : ℝ) : ℂ) := by
    funext x; push_cast; rfl
  rw [h]
  refine trace_psd_conj_nonneg P _ hP _ (fun x => Finset.prod_nonneg (fun j _ => ?_))
  split_ifs
  · positivity
  · exact le_refl 0

lemma piKron_append_eq {X : Type} [Fintype X] (N : ℕ) (S : Fin N → Matrix X X ℂ) :
    piKron (fun j : Fin (N + N) => (Fin.append S S) j) =
      (piKron S ⊗ₖ piKron S).submatrix (Fin.appendEquiv (α := X) N N).symm
        (Fin.appendEquiv (α := X) N N).symm := by
  ext x y
  simp only [piKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.appendEquiv_symm_apply]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]


lemma mom_gen (r n N : ℕ) (hr : 1 ≤ r) (hN : (N : ℝ) ^ 2 ≤ r) (f : Fin N → Fin n)
    (P : Matrix (Fin N → Fin (r * n)) (Fin N → Fin (r * n)) ℂ) (hP : P.PosSemidef)
    (hP1 : (1 - P).PosSemidef) :
    |∫ U, (P * piKron (fun j => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n (f j) *
        star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace.re ∂(haarU (Fin (r * n))) -
      P.trace.re / ((r * n : ℕ) : ℝ) ^ N| ≤
      P.trace.re / ((r * n : ℕ) : ℝ) ^ N * (7 * (N : ℝ) ^ 2 / r) := by
  set ks : Fin n → ℕ := fun i => Fintype.card {j // f j = i} with hksdef
  let e : Fin N ≃ Σ i, Fin (ks i) := (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight (fun i => Fintype.equivFin {j // f j = i}))
  have hks : ∑ i, ks i = N := by
    simp only [hksdef]
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_fin]
  let φ : ((Σ i, Fin (ks i)) → Fin (r * n)) ≃ (Fin N → Fin (r * n)) :=
    Equiv.arrowCongr e.symm (Equiv.refl _)
  set P' := P.submatrix φ φ with hP'def
  have hP' : P'.PosSemidef := hP.submatrix φ
  have hP1' : (1 - P').PosSemidef := by
    have h : 1 - P' = (1 - P).submatrix φ φ := by
      rw [hP'def]
      ext z w
      simp [Matrix.one_apply, φ.injective.eq_iff]
    rw [h]; exact hP1.submatrix φ
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hk : ((∑ i, ks i : ℕ) : ℝ) ^ 2 ≤ 1 / (1 / (r : ℝ)) := by
    rw [hks, one_div_one_div]; exact hN
  have h6 := lemma_6 (r * n) n ks P' hP' hP1' (haarSigma r n) (fun i => haarSigma_density r n hr i)
    (fun i j hij => haarSigma_orth r n i j hij) (1 / r) (fun i => opNorm_haarSigma r n hr i) hk
  have htr : P'.trace = P.trace := trace_submatrix_equiv' P φ
  have hpk : ∀ U : Matrix.unitaryGroup (Fin (r * n)) ℂ,
      (P' * piKron (fun s : (Σ i, Fin (ks i)) => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) *
        haarSigma r n s.1 * star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace =
      (P * piKron (fun j => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n (f j) *
        star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace := by
    intro U
    have h : piKron (fun s : (Σ i, Fin (ks i)) => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) *
        haarSigma r n s.1 * star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ)) =
        (piKron (fun j => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n (f j) *
          star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).submatrix φ φ := by
      ext z w
      simp only [piKron, Matrix.submatrix_apply]
      exact (Fintype.prod_equiv e _ _ (fun j => rfl)).symm
    rw [hP'def, h, Matrix.submatrix_mul_equiv, trace_submatrix_equiv']
  simp only [hpk, htr, hks] at h6
  convert h6 using 2
  ring

lemma cont_gen (r n t : ℕ) (f : Fin t → Fin n) (P : Matrix (Fin t → Fin (r * n)) (Fin t → Fin (r * n)) ℂ) :
    Continuous fun U : Matrix.unitaryGroup (Fin (r * n)) ℂ =>
      (P * piKron (fun j => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n (f j) *
        star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace.re := by
  have hc : Continuous fun U : Matrix.unitaryGroup (Fin (r * n)) ℂ =>
      piKron (fun j => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n (f j) *
        star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ)) := by
    apply continuous_pi; intro x; apply continuous_pi; intro y
    simp only [piKron]
    apply continuous_finsetProd
    intro j _
    fun_prop
  exact Complex.continuous_re.comp ((continuous_const.matrix_mul hc).matrix_trace)

lemma mom2_gen (r n t : ℕ) (hr : 1 ≤ r) (ht : ((t + t : ℕ) : ℝ) ^ 2 ≤ r) (f : Fin t → Fin n)
    (P : Matrix (Fin t → Fin (r * n)) (Fin t → Fin (r * n)) ℂ) (hP : P.PosSemidef)
    (hP1 : (1 - P).PosSemidef) :
    ∫ U, ((P * piKron (fun j => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n (f j) *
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
  have h5 := mom_gen r n (t + t) hr ht (Fin.append f f) PP hPPpsd hPP1
  have htrPP : PP.trace.re = (P.trace.re) ^ 2 := by
    rw [hPP, trace_submatrix_equiv', Matrix.trace_kronecker, Complex.mul_re]
    have := (Complex.nonneg_iff.mp hP.trace_nonneg).2
    rw [← this]; ring
  have hpt : ∀ U : Matrix.unitaryGroup (Fin (r * n)) ℂ,
      ((P * piKron (fun j => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n (f j) *
        star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace.re) ^ 2 =
      (PP * piKron (fun j => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) *
        haarSigma r n (Fin.append f f j) *
        star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace.re := by
    intro U
    have him := ((Complex.nonneg_iff.mp (tr_nonneg_gen r n t f P hP U)).2).symm
    set S : Fin t → Matrix (Fin (r * n)) (Fin (r * n)) ℂ := fun j =>
      (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n (f j) *
        star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) with hS
    have hfun : (fun j : Fin (t + t) => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) *
        haarSigma r n (Fin.append f f j) * star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ)) =
        fun j => Fin.append S S j := by
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [Fin.append_left, hS]
      · simp only [Fin.append_right, hS]
    rw [hfun, piKron_append_eq, hPP, Matrix.submatrix_mul_equiv, trace_submatrix_equiv',
      ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Complex.mul_re, him]
    ring
  simp only [hpt]
  rw [htrPP] at h5
  have hd : ((r * n : ℕ) : ℝ) ^ (t + t) = (((r * n : ℕ) : ℝ) ^ t) ^ 2 := by
    rw [← pow_mul, mul_two]
  rw [hd] at h5
  have := (abs_le.mp h5).2
  rw [div_pow]
  nlinarith [this]



lemma dev_gen (r n t : ℕ) (hr : 1 ≤ r) (ht2 : ((t + t : ℕ) : ℝ) ^ 2 ≤ r) (f : Fin t → Fin n)
    (P : Matrix (Fin t → Fin (r * n)) (Fin t → Fin (r * n)) ℂ) (hP : P.PosSemidef)
    (hP1 : (1 - P).PosSemidef) :
    ∫ U, |(P * piKron (fun j => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n (f j) *
        star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace.re -
        P.trace.re / ((r * n : ℕ) : ℝ) ^ t| ∂(haarU (Fin (r * n))) ≤
      Real.sqrt 42 * t * (P.trace.re / ((r * n : ℕ) : ℝ) ^ t) / Real.sqrt r := by
  set τ := P.trace.re / ((r * n : ℕ) : ℝ) ^ t with hτ
  set a : Matrix.unitaryGroup (Fin (r * n)) ℂ → ℝ := fun U =>
    (P * piKron (fun j => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n (f j) *
        star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace.re with ha
  have ca : Continuous a := cont_gen r n t f P
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hτ0 : 0 ≤ τ := by
    have := (Complex.nonneg_iff.mp hP.trace_nonneg).1
    positivity
  have ht1 : (t : ℝ) ^ 2 ≤ r := by
    have : (t : ℝ) ^ 2 ≤ ((t + t : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    linarith
  have h1 := mom_gen r n t hr ht1 f P hP hP1
  have h2 := mom2_gen r n t hr ht2 f P hP hP1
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




/-! ## Unrolling the collusion attack -/

def e0 (ι : Type) : (Fin 1 → ι) ≃ (Fin 1 × ι) where
  toFun x := (0, x 0)
  invFun p := fun _ => p.2
  left_inv x := by funext i; rw [Fin.fin_one_eq_zero i]
  right_inv p := by
    obtain ⟨u, a⟩ := p
    simp only [Prod.mk.injEq, and_true]
    exact (Fin.fin_one_eq_zero u).symm

lemma sub_mul_eq {α β m : Type} [Fintype α] [Fintype β] (e : α ≃ β) (X Y : Matrix m β ℂ)
    (M : Matrix α α ℂ) :
    X.submatrix id e * M * (Y.submatrix id e)ᴴ = X * M.submatrix e.symm e.symm * Yᴴ := by
  rw [Matrix.conjTranspose_submatrix]
  have hM : M = (M.submatrix e.symm e.symm).submatrix e e := by
    rw [Matrix.submatrix_submatrix]; simp
  conv_lhs => rw [hM]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

variable {Qe : QECM} (A : CollusionAttack Qe)

def Wm : (j : ℕ) → (Fin (j + 1) → DistinctPair Qe.M) →
    Matrix (Fin (A.dim (j + 1)) × Qe.ι) (Fin (j + 1) → Qe.ι) ℂ
  | 0, ms => ((A.V0 (ms 0)) ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)).submatrix id (e0 Qe.ι)
  | j + 1, ms => ((A.V j (ms (Fin.last (j + 1)))) ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)) *
      ((Wm j (Fin.init ms)) ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)).submatrix id (Fin.succFunEquiv Qe.ι (j + 1))

lemma piKron_e0 (S : Fin 1 → Matrix Qe.ι Qe.ι ℂ) :
    (piKron S).submatrix (e0 Qe.ι).symm (e0 Qe.ι).symm = (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ S 0 := by
  ext ⟨u, a⟩ ⟨v, c⟩
  rw [Fin.fin_one_eq_zero u, Fin.fin_one_eq_zero v]
  simp [piKron, e0, Matrix.kroneckerMap_apply]

lemma piKron_succ (j : ℕ) (S : Fin (j + 2) → Matrix Qe.ι Qe.ι ℂ) :
    (piKron S).submatrix (Fin.succFunEquiv Qe.ι (j + 1)).symm (Fin.succFunEquiv Qe.ι (j + 1)).symm =
      piKron (fun i : Fin (j + 1) => S (Fin.castSucc i)) ⊗ₖ S (Fin.last (j + 1)) := by
  ext ⟨x, a⟩ ⟨y, c⟩
  have hl : ∀ (z : Fin (j + 1) → Qe.ι) (u : Qe.ι) (i : Fin (j + 1)),
      (Fin.succFunEquiv Qe.ι (j + 1)).symm (z, u) (Fin.castSucc i) = z i := by
    intro z u i
    exact Fin.append_left z _ i
  have hr : ∀ (z : Fin (j + 1) → Qe.ι) (u : Qe.ι),
      (Fin.succFunEquiv Qe.ι (j + 1)).symm (z, u) (Fin.last (j + 1)) = u := by
    intro z u
    exact Fin.append_right (m := j + 1) (n := 1) z _ (0 : Fin 1)
  show (∏ i, S i ((Fin.succFunEquiv Qe.ι (j + 1)).symm (x, a) i)
      ((Fin.succFunEquiv Qe.ι (j + 1)).symm (y, c) i)) =
    (∏ i : Fin (j + 1), S (Fin.castSucc i) (x i) (y i)) * S (Fin.last (j + 1)) a c
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [hl x a i, hl y c i]
  · rw [hr x a, hr y c]


lemma collState_eq (k : Qe.K) (b : Bool) : ∀ (j : ℕ) (ms : Fin (j + 1) → DistinctPair Qe.M),
    collState A k b j ms =
      Wm A j ms * piKron (fun i => Qe.σ k (selMsg (ms i) b)) * (Wm A j ms)ᴴ
  | 0, ms => by
      show (A.V0 (ms 0) * (A.V0 (ms 0))ᴴ) ⊗ₖ Qe.σ k (selMsg (ms 0) b) =
        ((A.V0 (ms 0)) ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)).submatrix id (e0 Qe.ι) *
          piKron (fun i => Qe.σ k (selMsg (ms i) b)) *
          (((A.V0 (ms 0)) ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)).submatrix id (e0 Qe.ι))ᴴ
      rw [sub_mul_eq, piKron_e0, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  | j + 1, ms => by
      set V := A.V j (ms (Fin.last (j + 1))) with hV
      set W' := Wm A j (Fin.init ms) with hW'
      set σl := Qe.σ k (selMsg (ms (Fin.last (j + 1))) b) with hσl
      set e := Fin.succFunEquiv Qe.ι (j + 1) with he
      have ih := collState_eq k b j (Fin.init ms)
      calc collState A k b (j + 1) ms = (V * collState A k b j (Fin.init ms) * Vᴴ) ⊗ₖ σl := rfl
        _ = (V * (W' * piKron (fun i => Qe.σ k (selMsg ((Fin.init ms) i) b)) * W'ᴴ) * Vᴴ) ⊗ₖ σl := by
            rw [ih]
        _ = (V ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)) * ((W' ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)) *
              (piKron (fun i => Qe.σ k (selMsg ((Fin.init ms) i) b)) ⊗ₖ σl) *
              (W' ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ))ᴴ) * (V ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ))ᴴ := by
            simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
        _ = (V ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)) * ((W' ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)) *
              (piKron (fun i => Qe.σ k (selMsg (ms i) b))).submatrix e.symm e.symm *
              (W' ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ))ᴴ) * (V ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ))ᴴ := by
            rw [he, piKron_succ]
            rfl
        _ = (V ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)) * ((W' ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)).submatrix id e *
              piKron (fun i => Qe.σ k (selMsg (ms i) b)) *
              ((W' ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)).submatrix id e)ᴴ) *
              (V ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ))ᴴ := by
            rw [sub_mul_eq]
        _ = Wm A (j + 1) ms * piKron (fun i => Qe.σ k (selMsg (ms i) b)) * (Wm A (j + 1) ms)ᴴ := by
            show _ = ((V ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)) *
              (W' ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)).submatrix id e) *
              piKron (fun i => Qe.σ k (selMsg (ms i) b)) *
              ((V ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)) * (W' ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)).submatrix id e)ᴴ
            rw [Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]


lemma sum_succ {P : Type} [Fintype P] {M : Type} [AddCommMonoid M] (j : ℕ)
    (F : (Fin (j + 1) → P) → P → M) :
    ∑ ms : Fin (j + 2) → P, F (Fin.init ms) (ms (Fin.last (j + 1))) =
      ∑ ms' : Fin (j + 1) → P, ∑ pr : P, F ms' pr := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.succFunEquiv P (j + 1)) _ _ (fun ms => rfl)

lemma sum_one {P : Type} [Fintype P] {M : Type} [AddCommMonoid M] (F : P → M) :
    ∑ ms : Fin 1 → P, F (ms 0) = ∑ pr : P, F pr :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) P) _ _ (fun ms => rfl)

lemma sum_submatrix' {ι α β : Type} [Fintype ι] (M : ι → Matrix α α ℂ) (f g : β → α) :
    (∑ i, M i).submatrix f g = ∑ i, (M i).submatrix f g := by
  ext a c; simp [Matrix.sum_apply]

lemma sum_kronecker_one {ι α β : Type} [Fintype ι] [DecidableEq β] (M : ι → Matrix α α ℂ) :
    (∑ i, M i) ⊗ₖ (1 : Matrix β β ℂ) = ∑ i, (M i ⊗ₖ (1 : Matrix β β ℂ)) := by
  ext a c; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

lemma sub_id_mul {α β m : Type} [Fintype α] [Fintype β] [Fintype m] (e : α ≃ β) (X Y : Matrix m β ℂ) :
    (X.submatrix id e)ᴴ * Y.submatrix id e = (Xᴴ * Y).submatrix e e := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]

lemma sum_conj_kron {P α γ δ : Type} [Fintype P] [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    (K : Matrix (α × γ) δ ℂ) (X : P → Matrix α α ℂ) (hX : ∑ pr, X pr = 1) :
    ∑ pr, Kᴴ * (X pr ⊗ₖ (1 : Matrix γ γ ℂ)) * K = Kᴴ * K := by
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← sum_kronecker_one, hX, Matrix.one_kronecker_one,
    Matrix.mul_one]

lemma Wm_succ_eq (j : ℕ) (ms : Fin (j + 2) → DistinctPair Qe.M) :
    Wm A (j + 1) ms = (((A.V j (ms (Fin.last (j + 1)))) ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)) *
      ((Wm A j (Fin.init ms)) ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ))).submatrix id (Fin.succFunEquiv Qe.ι (j + 1)) := by
  show ((A.V j (ms (Fin.last (j + 1)))) ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)) *
      ((Wm A j (Fin.init ms)) ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)).submatrix id (Fin.succFunEquiv Qe.ι (j + 1)) = _
  ext a c
  simp [Matrix.mul_apply]

lemma sum_WW (hA : IsCollusionAttack A) : ∀ j, j ≤ A.q →
    ∑ ms : Fin (j + 1) → DistinctPair Qe.M, (Wm A j ms)ᴴ * Wm A j ms = 1
  | 0, _ => by
      have h0 := hA.2.2.2.1
      show ∑ ms : Fin 1 → DistinctPair Qe.M,
        (((A.V0 (ms 0)) ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)).submatrix id (e0 Qe.ι))ᴴ *
          ((A.V0 (ms 0)) ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)).submatrix id (e0 Qe.ι) = 1
      simp only [sub_id_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [sum_one (fun pr => (((A.V0 pr)ᴴ * A.V0 pr) ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)).submatrix
        (e0 Qe.ι) (e0 Qe.ι)), ← sum_submatrix', ← sum_kronecker_one, h0, Matrix.one_kronecker_one,
        Matrix.submatrix_one_equiv]
  | j + 1, hj => by
      have hV := hA.2.2.2.2.1 j (by omega)
      have ih := sum_WW hA j (by omega)
      set e := Fin.succFunEquiv Qe.ι (j + 1) with he
      have e1 : ∀ ms : Fin (j + 2) → DistinctPair Qe.M, (Wm A (j + 1) ms)ᴴ * Wm A (j + 1) ms =
          (((Wm A j (Fin.init ms)) ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ))ᴴ *
            (((A.V j (ms (Fin.last (j + 1))))ᴴ * A.V j (ms (Fin.last (j + 1)))) ⊗ₖ
              (1 : Matrix Qe.ι Qe.ι ℂ)) *
            ((Wm A j (Fin.init ms)) ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ))).submatrix e e := by
        intro ms
        rw [Wm_succ_eq, sub_id_mul]
        congr 1
        have hVV : ((A.V j (ms (Fin.last (j + 1)))) ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ))ᴴ *
            ((A.V j (ms (Fin.last (j + 1)))) ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)) =
            ((A.V j (ms (Fin.last (j + 1))))ᴴ * A.V j (ms (Fin.last (j + 1)))) ⊗ₖ
              (1 : Matrix Qe.ι Qe.ι ℂ) := by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
            Matrix.mul_one]
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
          ((A.V j (ms (Fin.last (j + 1)))) ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ))ᴴ, hVV, ← Matrix.mul_assoc]
      simp only [e1]
      rw [sum_succ (F := fun ms' pr => (((Wm A j ms') ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ))ᴴ *
            (((A.V j pr)ᴴ * A.V j pr) ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)) *
            ((Wm A j ms') ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ))).submatrix e e)]
      have e2 : ∀ ms' : Fin (j + 1) → DistinctPair Qe.M,
          ∑ pr, (((Wm A j ms') ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ))ᴴ *
            (((A.V j pr)ᴴ * A.V j pr) ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)) *
            ((Wm A j ms') ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ))).submatrix e e =
          (((Wm A j ms')ᴴ * Wm A j ms') ⊗ₖ (1 : Matrix Qe.ι Qe.ι ℂ)).submatrix e e := by
        intro ms'
        rw [← sum_submatrix', sum_conj_kron _ _ hV, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      simp only [e2]
      rw [← sum_submatrix', ← sum_kronecker_one, ih, Matrix.one_kronecker_one,
        Matrix.submatrix_one_equiv]


lemma sum_tr_collState (hA : IsCollusionAttack A) (k : Qe.K) (b : Bool)
    (htr : ∀ m, (Qe.σ k m).trace = 1) : ∀ j, j ≤ A.q →
    ∑ ms : Fin (j + 1) → DistinctPair Qe.M, (collState A k b j ms).trace = 1
  | 0, _ => by
      have h0 := hA.2.2.2.1
      show ∑ ms : Fin 1 → DistinctPair Qe.M,
        ((A.V0 (ms 0) * (A.V0 (ms 0))ᴴ) ⊗ₖ Qe.σ k (selMsg (ms 0) b)).trace = 1
      simp only [Matrix.trace_kronecker, htr, mul_one]
      rw [sum_one (fun pr => (A.V0 pr * (A.V0 pr)ᴴ).trace)]
      simp only [Matrix.trace_mul_comm (A.V0 _)]
      rw [← Matrix.trace_sum, h0, Matrix.trace_one]
      simp
  | j + 1, hj => by
      have hV := hA.2.2.2.2.1 j (by omega)
      have ih := sum_tr_collState hA k b htr j (by omega)
      have e1 : ∀ ms : Fin (j + 2) → DistinctPair Qe.M, (collState A k b (j + 1) ms).trace =
          (((A.V j (ms (Fin.last (j + 1))))ᴴ * A.V j (ms (Fin.last (j + 1)))) *
            collState A k b j (Fin.init ms)).trace := by
        intro ms
        show ((A.V j (ms (Fin.last (j + 1))) * collState A k b j (Fin.init ms) *
          (A.V j (ms (Fin.last (j + 1))))ᴴ) ⊗ₖ Qe.σ k (selMsg (ms (Fin.last (j + 1))) b)).trace = _
        rw [Matrix.trace_kronecker, htr, mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      simp only [e1]
      rw [sum_succ (F := fun ms' pr => (((A.V j pr)ᴴ * A.V j pr) * collState A k b j ms').trace)]
      have e2 : ∀ ms' : Fin (j + 1) → DistinctPair Qe.M,
          ∑ pr, (((A.V j pr)ᴴ * A.V j pr) * collState A k b j ms').trace =
            (collState A k b j ms').trace := by
        intro ms'
        rw [← Matrix.trace_sum, ← Matrix.sum_mul, hV, Matrix.one_mul]
      simp only [e2]
      exact ih


lemma two_real_bound (p0 p1 c0 c1 : ℝ) (h0 : 0 ≤ p0) (h1 : 0 ≤ p1) (hs : p0 + p1 = 1) :
    p0 * c0 + p1 * c1 ≤ max c0 c1 := by
  calc p0 * c0 + p1 * c1 ≤ p0 * max c0 c1 + p1 * max c0 c1 :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h0)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) h1)
    _ = max c0 c1 := by rw [← add_mul, hs, one_mul]

def hatP (r n : ℕ) (A : CollusionAttack (haarQECM r n)) (x : Fin A.xCard)
    (ms : Fin (A.q + 1) → DistinctPair (haarQECM r n).M) :
    Matrix (Fin (A.q + 1) → Fin (r * n)) (Fin (A.q + 1) → Fin (r * n)) ℂ :=
  (Wm A A.q ms)ᴴ * A.P x * Wm A A.q ms

lemma tr_eq_hat (r n : ℕ) (A : CollusionAttack (haarQECM r n)) (x : Fin A.xCard)
    (ms : Fin (A.q + 1) → DistinctPair (haarQECM r n).M) (U : Matrix.unitaryGroup (Fin (r * n)) ℂ)
    (b : Bool) :
    (A.P x * collState A U b A.q ms).trace =
      (hatP r n A x ms *
        piKron (fun i => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n (selMsg (ms i) b) *
          star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace := by
  refine (congrArg (fun M => (A.P x * M).trace) (collState_eq A U b A.q ms)).trans ?_
  have h1 : ∀ (P0 : Matrix (Fin (A.dim (A.q + 1)) × (haarQECM r n).ι)
      (Fin (A.dim (A.q + 1)) × (haarQECM r n).ι) ℂ)
      (W0 : Matrix (Fin (A.dim (A.q + 1)) × (haarQECM r n).ι) (Fin (A.q + 1) → (haarQECM r n).ι) ℂ)
      (S0 : Matrix (Fin (A.q + 1) → (haarQECM r n).ι) (Fin (A.q + 1) → (haarQECM r n).ι) ℂ),
      (P0 * (W0 * S0 * W0ᴴ)).trace = (W0ᴴ * P0 * W0 * S0).trace := by
    intro P0 W0 S0
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  exact h1 _ _ _

lemma hatP_psd (r n : ℕ) (A : CollusionAttack (haarQECM r n)) (hA : IsCollusionAttack A)
    (x : Fin A.xCard) (ms : Fin (A.q + 1) → DistinctPair (haarQECM r n).M) :
    (hatP r n A x ms).PosSemidef :=
  (hA.2.2.2.2.2.1 x).conjTranspose_mul_mul_same _

lemma hatP_sum (r n : ℕ) (A : CollusionAttack (haarQECM r n)) (hA : IsCollusionAttack A) :
    ∑ p : Fin A.xCard × (Fin (A.q + 1) → DistinctPair (haarQECM r n).M), hatP r n A p.1 p.2 = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h1 : ∀ ms : Fin (A.q + 1) → DistinctPair (haarQECM r n).M,
      ∑ x, (Wm A A.q ms)ᴴ * A.P x * Wm A A.q ms = (Wm A A.q ms)ᴴ * Wm A A.q ms := by
    intro ms
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hA.2.2.2.2.2.2, Matrix.mul_one]
  have h2 : ∑ ms : Fin (A.q + 1) → DistinctPair (haarQECM r n).M,
      ∑ x, (Wm A A.q ms)ᴴ * A.P x * Wm A A.q ms = 1 := by
    simp only [h1]
    exact sum_WW A hA A.q le_rfl
  exact h2


lemma main7 (r n : ℕ) (hr : 1 ≤ r) (A : CollusionAttack (haarQECM r n))
    (hA : IsCollusionAttack A) :
    collusionValue A ≤ 1 / 2 + 7 * ((A.q + 1 : ℕ) : ℝ) / Real.sqrt r := by
  set N := A.q + 1 with hNdef
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
  set fa : Fin A.xCard × (Fin N → DistinctPair (haarQECM r n).M) →
      Matrix.unitaryGroup (Fin (r * n)) ℂ → ℝ := fun p U =>
    (hatP r n A p.1 p.2 * piKron (fun i => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) *
      haarSigma r n (selMsg (p.2 i) false) * star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace.re
    with hfa
  set fb : Fin A.xCard × (Fin N → DistinctPair (haarQECM r n).M) →
      Matrix.unitaryGroup (Fin (r * n)) ℂ → ℝ := fun p U =>
    (hatP r n A p.1 p.2 * piKron (fun i => (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) *
      haarSigma r n (selMsg (p.2 i) true) * star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ))).trace.re
    with hfb
  have ca : ∀ p, Continuous (fa p) := fun p => cont_gen r n N _ _
  have cb : ∀ p, Continuous (fb p) := fun p => cont_gen r n N _ _
  have fa0 : ∀ p U, 0 ≤ fa p U := fun p U =>
    (Complex.nonneg_iff.mp (tr_nonneg_gen r n N _ _ (hatP_psd r n A hA p.1 p.2) U)).1
  have fb0 : ∀ p U, 0 ≤ fb p U := fun p U =>
    (Complex.nonneg_iff.mp (tr_nonneg_gen r n N _ _ (hatP_psd r n A hA p.1 p.2) U)).1
  have htrσ : ∀ (U : Matrix.unitaryGroup (Fin (r * n)) ℂ) (m : (haarQECM r n).M),
      ((haarQECM r n).σ U m).trace = 1 := by
    intro U m
    show ((U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * haarSigma r n m *
      star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ)).trace = 1
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hu : star (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) * (U : Matrix (Fin (r * n)) (Fin (r * n)) ℂ) = 1 :=
      congrArg Subtype.val (Unitary.star_mul_self U)
    rw [hu, Matrix.one_mul, trace_haarSigma r n hr m]
  have hsum : ∀ (b : Bool) (U : Matrix.unitaryGroup (Fin (r * n)) ℂ),
      ∑ p : Fin A.xCard × (Fin N → DistinctPair (haarQECM r n).M),
        (A.P p.1 * collState A U b A.q p.2).trace.re = 1 := by
    intro b U
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h1 : ∀ ms : Fin N → DistinctPair (haarQECM r n).M,
        ∑ x, (A.P x * collState A U b A.q ms).trace.re = (collState A U b A.q ms).trace.re := by
      intro ms
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hA.2.2.2.2.2.2, Matrix.one_mul]
    simp only [h1]
    rw [← Complex.re_sum, sum_tr_collState A hA U b (htrσ U) A.q le_rfl]
    simp
  have hsa : ∀ U, ∑ p, fa p U = 1 := by
    intro U
    rw [← hsum false U]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [hfa]; dsimp only
    rw [tr_eq_hat]
  have hsb : ∀ U, ∑ p, fb p U = 1 := by
    intro U
    rw [← hsum true U]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [hfb]; dsimp only
    rw [tr_eq_hat]
  have hpt : ∀ U : Matrix.unitaryGroup (Fin (r * n)) ℂ,
      (1 / 2 : ℝ) * ∑ b : Bool, ∑ x, ∑ ms : Fin (A.q + 1) → DistinctPair (haarQECM r n).M,
        A.p x U b * ((A.P x * collState A U b A.q ms).trace).re ≤
        (1 / 2) * ∑ p, max (fa p U) (fb p U) := by
    intro U
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Fintype.sum_bool, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    apply Finset.sum_le_sum; intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro ms _
    have e1 : fa (x, ms) U = (A.P x * collState A U false A.q ms).trace.re := by
      rw [hfa]; dsimp only; rw [tr_eq_hat]
    have e2 : fb (x, ms) U = (A.P x * collState A U true A.q ms).trace.re := by
      rw [hfb]; dsimp only; rw [tr_eq_hat]
    rw [e1, e2, add_comm]
    exact two_real_bound _ _ _ _ (hA.1 x U false) (hA.1 x U true) (hA.2.1 x U)
  have hG : ∀ U, (1 / 2 : ℝ) * ∑ p, max (fa p U) (fb p U) =
      1 / 2 + (1 / 4) * ∑ p, |fa p U - fb p U| := by
    intro U
    simp only [max_eq_half, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hsa, hsb]
    ring
  have hpos : (0 : ℝ) ≤ 1 / 2 + 7 * ((A.q + 1 : ℕ) : ℝ) / Real.sqrt r := by positivity
  show ∫ U : Matrix.unitaryGroup (Fin (r * n)) ℂ,
      (1 / 2 : ℝ) * ∑ b : Bool, ∑ x, ∑ ms : Fin (A.q + 1) → DistinctPair (haarQECM r n).M,
        A.p x U b * ((A.P x * collState A U b A.q ms).trace).re ∂(haarU (Fin (r * n))) ≤ _
  by_cases hint : Integrable (fun U : Matrix.unitaryGroup (Fin (r * n)) ℂ =>
      (1 / 2 : ℝ) * ∑ b : Bool, ∑ x, ∑ ms : Fin (A.q + 1) → DistinctPair (haarQECM r n).M,
        A.p x U b * ((A.P x * collState A U b A.q ms).trace).re) (haarU (Fin (r * n)))
  swap
  · rw [integral_undef hint]; exact hpos
  have hNN : ((A.q + 1 : ℕ) : ℝ) = (N : ℝ) := rfl
  by_cases htt : ((N + N : ℕ) : ℝ) ^ 2 ≤ r
  · -- main case
    have habs : ∀ p, Continuous fun U => |fa p U - fb p U| := fun p => ((ca p).sub (cb p)).abs
    have hint2 : Integrable (fun U => (1 / 2 : ℝ) + (1 / 4) * ∑ p, |fa p U - fb p U|)
        (haarU (Fin (r * n))) := by
      apply integrable_of_cont
      fun_prop
    refine (integral_mono hint hint2 (fun U => (hpt U).trans (le_of_eq (hG U)))).trans ?_
    rw [integral_add (integrable_const _) (by apply integrable_of_cont; fun_prop),
      integral_const, integral_const_mul,
      integral_finsetSum (f := fun p U => |fa p U - fb p U|) _
        (fun p _ => integrable_of_cont (habs p))]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    set τ : Fin A.xCard × (Fin N → DistinctPair (haarQECM r n).M) → ℝ := fun p =>
      (hatP r n A p.1 p.2).trace.re / ((r * n : ℕ) : ℝ) ^ N with hτ
    have hPc : ∀ p : Fin A.xCard × (Fin N → DistinctPair (haarQECM r n).M),
        (1 - hatP r n A p.1 p.2).PosSemidef := by
      intro p
      have h : 1 - hatP r n A p.1 p.2 = ∑ y ∈ Finset.univ.erase p, hatP r n A y.1 y.2 := by
        rw [← hatP_sum r n A hA, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]; abel
      rw [h]; exact Matrix.posSemidef_sum _ (fun y _ => hatP_psd r n A hA y.1 y.2)
    have hdev : ∀ p : Fin A.xCard × (Fin N → DistinctPair (haarQECM r n).M),
        ∫ U, |fa p U - fb p U| ∂(haarU (Fin (r * n))) ≤
        2 * (Real.sqrt 42 * N * τ p / Real.sqrt r) := by
      intro p
      have h1 := dev_gen r n N hr htt (fun i => selMsg (p.2 i) false) (hatP r n A p.1 p.2)
        (hatP_psd r n A hA p.1 p.2) (hPc p)
      have h2 := dev_gen r n N hr htt (fun i => selMsg (p.2 i) true) (hatP r n A p.1 p.2)
        (hatP_psd r n A hA p.1 p.2) (hPc p)
      have hle : ∫ U, |fa p U - fb p U| ∂(haarU (Fin (r * n))) ≤
          ∫ U, (|fa p U - τ p| + |fb p U - τ p|) ∂(haarU (Fin (r * n))) := by
        apply integral_mono (integrable_of_cont (habs p))
          (integrable_of_cont ((((ca p).sub continuous_const).abs).add
            (((cb p).sub continuous_const).abs)))
        intro U
        have := abs_sub_le (fa p U) (τ p) (fb p U)
        rw [abs_sub_comm (τ p) (fb p U)] at this
        exact this
      rw [integral_add (f := fun U => |fa p U - τ p|) (g := fun U => |fb p U - τ p|)
        (integrable_of_cont (((ca p).sub continuous_const).abs))
        (integrable_of_cont (((cb p).sub continuous_const).abs))] at hle
      have h1' : ∫ U, |fa p U - τ p| ∂(haarU (Fin (r * n))) ≤ Real.sqrt 42 * N * τ p / Real.sqrt r := h1
      have h2' : ∫ U, |fb p U - τ p| ∂(haarU (Fin (r * n))) ≤ Real.sqrt 42 * N * τ p / Real.sqrt r := h2
      linarith
    have hτsum : ∑ p, τ p = 1 := by
      simp only [hτ]
      rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, hatP_sum r n A hA, Matrix.trace_one,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      have hn : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        have h1 := hA.2.2.2.1
        have hemp : IsEmpty (DistinctPair (haarQECM r n).M) := by
          constructor
          intro pr
          exact absurd (show (pr.1.1 : Fin n).val < n from (pr.1.1 : Fin n).isLt) (by omega)
        rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
        have h2 := congrFun (congrFun h1 0) 0
        simp at h2
      have : (0 : ℝ) < ((r * n : ℕ) : ℝ) ^ N := by
        have : 0 < r * n := by positivity
        positivity
      rw [Complex.natCast_re, Nat.cast_pow]
      exact div_self (ne_of_gt this)
    have hsum2 : ∑ p, ∫ U, |fa p U - fb p U| ∂(haarU (Fin (r * n))) ≤
        2 * (Real.sqrt 42 * N / Real.sqrt r) := by
      refine (Finset.sum_le_sum (fun p _ => hdev p)).trans (le_of_eq ?_)
      have : ∀ p, 2 * (Real.sqrt 42 * N * τ p / Real.sqrt r) = 2 * (Real.sqrt 42 * N / Real.sqrt r) * τ p :=
        fun p => by ring
      simp only [this]
      rw [← Finset.mul_sum, hτsum, mul_one]
    have h42 : Real.sqrt 42 ≤ 14 := by
      rw [show (14 : ℝ) = Real.sqrt (14 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have ht0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have : 1 / 4 * (2 * (Real.sqrt 42 * N / Real.sqrt r)) ≤ 7 * (N : ℝ) / Real.sqrt r := by
      rw [show 1 / 4 * (2 * (Real.sqrt 42 * N / Real.sqrt r)) = (Real.sqrt 42 / 2) * N / Real.sqrt r by ring]
      apply div_le_div_of_nonneg_right _ hsr.le
      nlinarith
    rw [hNN]
    nlinarith
  · -- trivial case
    push Not at htt
    have hle1 : ∀ U : Matrix.unitaryGroup (Fin (r * n)) ℂ,
        (1 / 2 : ℝ) * ∑ b : Bool, ∑ x, ∑ ms : Fin (A.q + 1) → DistinctPair (haarQECM r n).M,
          A.p x U b * ((A.P x * collState A U b A.q ms).trace).re ≤ 1 := by
      intro U
      refine (hpt U).trans ?_
      have : ∀ p, max (fa p U) (fb p U) ≤ fa p U + fb p U := fun p =>
        max_le (by linarith [fb0 p U]) (by linarith [fa0 p U])
      calc (1 / 2 : ℝ) * ∑ p, max (fa p U) (fb p U) ≤ (1 / 2) * ∑ p, (fa p U + fb p U) := by
            gcongr with p; exact this p
        _ = 1 := by
          have h1 := hsa U; have h2 := hsb U
          rw [Finset.sum_add_distrib]; linarith
    refine (integral_mono hint (integrable_const 1) hle1).trans ?_
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h2t : Real.sqrt r < 2 * N := by
      rw [show (2 : ℝ) * N = Real.sqrt ((2 * N) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      apply Real.sqrt_lt_sqrt hrpos.le
      push_cast at htt; nlinarith
    have : (1 : ℝ) / 2 ≤ 7 * (N : ℝ) / Real.sqrt r := by
      rw [le_div_iff₀ hsr]; nlinarith
    rw [hNN]
    linarith

end

end W81s

open UntelegraphableEnc in
theorem solution (r n : ℕ) (hr : 1 ≤ r) (A : CollusionAttack (haarQECM r n))
    (hA : IsCollusionAttack A) :
    collusionValue A ≤ 1 / 2 + 7 * ((A.q + 1 : ℕ) : ℝ) / Real.sqrt r :=
  W81s.main7 r n hr A hA
