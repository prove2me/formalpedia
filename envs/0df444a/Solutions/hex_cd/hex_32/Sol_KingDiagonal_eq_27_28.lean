-- Prove2me | solution 1 for KingDiagonal.eq_27_28
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:46:55.6178+00:00
-- url     : https://prove2.me/submissions/2612c6bb-350c-4ea3-a4c2-d43d34f55dc1

import Mathlib
import Definitions.hex_6b.hex_92.Def_QAlgorithms_Papers_Independent_Claimed50_P48
import Definitions.hex_e0.hex_26.Def_KingDiagonal_IsDiagonalMap
import Definitions.hex_4d.hex_8b.Def_KingDiagonal_weightMatrix
import Definitions.hex_6f.hex_6b.Def_KingDiagonal_tau
import Definitions.hex_d3.hex_a4.Def_KingDiagonal_sqrtBlockRow
import Definitions.hex_3d.hex_61.Def_KingDiagonal_blockDiag

open QAlgorithms QAlgorithms.Papers.Independent.Claimed50.P48
open KingDiagonal
open QAlgorithms.Papers.Independent.Information100.P50 (schattenNorm)
open scoped Matrix Kronecker ComplexOrder

lemma psd_apply_eq_zero_of_diag {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) {i : ι} (h : A i i = 0) (j : ι) : A j i = 0 ∧ A i j = 0 := by
  have h1 : star (Pi.single i (1:ℂ)) ⬝ᵥ A *ᵥ (Pi.single i 1) = 0 := by
    simp [Matrix.mulVec_single, h]
  have h2 := (hA.dotProduct_mulVec_zero_iff _).1 h1
  have h3 : A j i = 0 := by
    have := congrFun h2 j
    simpa [Matrix.mulVec_single] using this
  refine ⟨h3, ?_⟩
  have := hA.1.apply j i
  rw [h3] at this; simpa using this

lemma superopTensor_apply {n k n' m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (Φ : Superop n n') (Ψ : Superop k m) (X : Matrix (n × k) (n × k) ℂ) i a j b :
    superopTensor Φ Ψ X (i,a) (j,b) = ∑ c, ∑ e, ∑ d, ∑ f, X (c,e) (d,f) * (Φ (Matrix.single c d 1) i j * Ψ (Matrix.single e f 1) a b) := by
  simp [superopTensor, Matrix.sum_apply, Matrix.kroneckerMap_apply]

lemma alpha_nonneg {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {ρ : Matrix (n × k) (n × k) ℂ} (hρ : ρ.PosSemidef) (i : n) : 0 ≤ alpha ρ i := by
  unfold alpha
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun a _ => (Complex.nonneg_iff.1 (hρ.diag_nonneg (i := (i,a)))).1

lemma alpha_zero {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {ρ : Matrix (n × k) (n × k) ℂ} (hρ : ρ.PosSemidef) {i : n} (h : alpha ρ i = 0) (a : k) (q) :
    ρ (i,a) q = 0 ∧ ρ q (i,a) = 0 := by
  have hd : ρ (i,a) (i,a) = 0 := by
    unfold alpha at h
    rw [Complex.re_sum] at h
    have hnn : ∀ b ∈ Finset.univ, 0 ≤ (ρ (i,b) (i,b)).re := fun b _ =>
      (Complex.nonneg_iff.1 (hρ.diag_nonneg (i := (i,b)))).1
    have hre := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h a (Finset.mem_univ _)
    have him := (Complex.nonneg_iff.1 (hρ.diag_nonneg (i := (i,a)))).2
    apply Complex.ext <;> simp [hre, ← him]
  have := psd_apply_eq_zero_of_diag hρ hd q
  exact ⟨this.2, this.1⟩

lemma weight_mul_tau {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {ρ : Matrix (n × k) (n × k) ℂ} (hρ : ρ.PosSemidef) (i j : n) (e f : k) :
    weightMatrix ρ i j * tau ρ (i,e) (j,f) = ρ (i,e) (j,f) := by
  simp only [weightMatrix, tau, Matrix.of_apply]
  by_cases hs : Real.sqrt (alpha ρ i * alpha ρ j) = 0
  · rw [Real.sqrt_eq_zero (mul_nonneg (alpha_nonneg hρ i) (alpha_nonneg hρ j))] at hs
    rcases mul_eq_zero.1 hs with h | h
    · simp [(alpha_zero hρ h e (j,f)).1]
    · simp [(alpha_zero hρ h f (i,e)).2]
  · rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs]; simp

lemma sum4_ite {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] (i j : n)
    (F : n → k → n → k → ℂ) :
    ∑ c, ∑ e, ∑ d, ∑ f, (if c = i ∧ d = j then F c e d f else 0) = ∑ e, ∑ f, F i e j f := by
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro d _ hd; simp [hd]
    · simp
  · intro c _ hc; simp [hc]
  · simp


lemma eq15_lemma {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] (Φ : Superop n n) (hΦ : IsDiagonalMap Φ)
    (Ψ : Superop k m)
    (ρ : Matrix (n × k) (n × k) ℂ) (hρ : IsDensityMatrix ρ) :
    superopTensor Φ Ψ ρ =
      (Φ (weightMatrix ρ) ⊗ₖ (Matrix.of fun _ _ => (1 : ℂ) : Matrix m m ℂ)) ⊙
        superopTensor (id : Superop n n) Ψ (tau ρ) := by
  obtain ⟨C, -, hC⟩ := hΦ
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.hadamard_apply, superopTensor_apply, superopTensor_apply, Matrix.kroneckerMap_apply]
  simp only [hC, Matrix.hadamard_apply, id, Matrix.single_apply, Matrix.of_apply, mul_one]
  have e1 : ∀ x x_1 x_2 x_3, ρ (x, x_1) (x_2, x_3) * ((C i j * if x = i ∧ x_2 = j then 1 else 0) * Ψ (Matrix.single x_1 x_3 1) a b)
      = if x = i ∧ x_2 = j then C i j * (ρ (x, x_1) (x_2, x_3) * Ψ (Matrix.single x_1 x_3 1) a b) else 0 := by
    intros; split_ifs <;> ring
  have e2 : ∀ x x_1 x_2 x_3, tau ρ (x, x_1) (x_2, x_3) * ((if x = i ∧ x_2 = j then 1 else 0) * Ψ (Matrix.single x_1 x_3 1) a b)
      = if x = i ∧ x_2 = j then tau ρ (x, x_1) (x_2, x_3) * Ψ (Matrix.single x_1 x_3 1) a b else 0 := by
    intros; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
    Finset.sum_congr rfl fun x3 _ => e1 x x1 x2 x3]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
    Finset.sum_congr rfl fun x3 _ => e2 x x1 x2 x3]
  rw [sum4_ite, sum4_ite (F := fun c e d f => tau ρ (c, e) (d, f) * Ψ (Matrix.single e f 1) a b)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [← weight_mul_tau hρ.1 i j e f]; ring

lemma tau_eq {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {ρ : Matrix (n × k) (n × k) ℂ} (hρ : ρ.PosSemidef) :
    tau ρ = Matrix.diagonal (fun p : n × k => (((Real.sqrt (alpha ρ p.1))⁻¹ : ℝ) : ℂ)) * ρ *
      Matrix.diagonal (fun p : n × k => (((Real.sqrt (alpha ρ p.1))⁻¹ : ℝ) : ℂ)) := by
  ext p q
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [tau, Matrix.of_apply]
  rw [Real.sqrt_mul (alpha_nonneg hρ _), mul_inv]
  push_cast; ring

lemma tau_psd {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {ρ : Matrix (n × k) (n × k) ℂ} (hρ : ρ.PosSemidef) : (tau ρ).PosSemidef := by
  rw [tau_eq hρ]
  have := hρ.mul_mul_conjTranspose_same (Matrix.diagonal (fun p : n × k => (((Real.sqrt (alpha ρ p.1))⁻¹ : ℝ) : ℂ)))
  convert this using 2
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext p; simp

lemma superopTensor_id_kraus {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] {r : ℕ} (E : Fin r → Matrix m k ℂ) (X : Matrix (n × k) (n × k) ℂ) :
    superopTensor (id : Superop n n) (krausApply E) X =
      ∑ t, ((1 : Matrix n n ℂ) ⊗ₖ E t) * X * ((1 : Matrix n n ℂ) ⊗ₖ E t)ᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [superopTensor_apply, Matrix.sum_apply]
  simp only [krausApply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, id, Matrix.single_apply]
  simp only [ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, star_zero, star_one, star_mul', Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [apply_ite star, star_zero, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [show (∑ x, ∑ x_1, ∑ i_1, X (i, x) (j, x_1) * (E i_1 a x * star (E i_1 b x_1))) =
    ∑ x, ∑ i_1, ∑ x_1, X (i, x) (j, x_1) * (E i_1 a x * star (E i_1 b x_1)) from
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => ?_
  ring

lemma kraus_tensor_psd {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] (Ψ : Superop k m) (hΨ : FiniteKrausCP Ψ)
    {X : Matrix (n × k) (n × k) ℂ} (hX : X.PosSemidef) :
    (superopTensor (id : Superop n n) Ψ X).PosSemidef := by
  obtain ⟨r, E, rfl⟩ := hΨ
  rw [superopTensor_id_kraus]
  exact Matrix.posSemidef_sum _ fun t _ => hX.mul_mul_conjTranspose_same _

lemma sqrt_mul_sqrt_psd {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    cfc Real.sqrt M * (cfc Real.sqrt M)ᴴ = M := by
  have hS : (cfc Real.sqrt M)ᴴ = cfc Real.sqrt M := (IsSelfAdjoint.cfc (f := Real.sqrt) (a := M)).star_eq
  rw [hS, ← cfc_mul Real.sqrt Real.sqrt M]
  conv_rhs => rw [← cfc_id' ℝ M hM.1.isSelfAdjoint]
  apply cfc_congr
  intro x hx
  rw [hM.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Real.mul_self_sqrt (hM.eigenvalues_nonneg i)

open Polynomial

lemma exists_interp (S : Finset ℝ) (f : ℝ → ℝ) : ∃ q : ℝ[X], ∀ x ∈ S, q.eval x = f x :=
  ⟨Lagrange.interpolate S id f, fun x hx => by
    simpa using Lagrange.eval_interpolate_at_node (v := id) (r := f) (Set.injOn_id _) hx⟩

lemma cfc_eq_aeval {ι : Type*} [Fintype ι] [DecidableEq ι] (a : Matrix ι ι ℂ) (ha : a.IsHermitian)
    (f : ℝ → ℝ) (q : ℝ[X]) (hq : ∀ x ∈ spectrum ℝ a, q.eval x = f x) :
    cfc f a = aeval a q := by
  rw [← cfc_polynomial q a ha.isSelfAdjoint]
  exact cfc_congr fun x hx => (hq x hx).symm

noncomputable def blockDiagAlgHom (n s : Type*) [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s] :
    (n → Matrix s s ℂ) →ₐ[ℝ] Matrix (n × s) (n × s) ℂ where
  toFun := blockDiag
  map_one' := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp [blockDiag, Matrix.one_apply]; by_cases h : i = j <;> simp [h]
  map_mul' X Y := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [blockDiag, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Pi.mul_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  map_zero' := by ext ⟨i, a⟩ ⟨j, b⟩; simp [blockDiag]
  map_add' X Y := by ext ⟨i, a⟩ ⟨j, b⟩; simp [blockDiag]; split_ifs <;> simp
  commutes' r := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [blockDiag, Matrix.algebraMap_matrix_apply, Algebra.algebraMap_eq_smul_one]
    by_cases h : i = j <;> by_cases h2 : a = b <;> simp [h, h2, Matrix.one_apply]

noncomputable def kronOneAlgHom (n s : Type*) [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s] :
    Matrix n n ℂ →ₐ[ℝ] Matrix (n × s) (n × s) ℂ where
  toFun X := X ⊗ₖ (1 : Matrix s s ℂ)
  map_one' := by simp
  map_mul' X Y := by rw [← Matrix.mul_kronecker_mul, mul_one]
  map_zero' := by simp
  map_add' X Y := by simp [Matrix.add_kronecker]
  commutes' r := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker]


lemma trace_cfc_herm {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) : (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  rw [show (star (hA.eigenvectorUnitary : Matrix ι ι ℂ)) * (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1 from
    Unitary.coe_star_mul_self _, one_mul, Matrix.trace_diagonal]
  rfl

lemma eig_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (i : ι) : hA.1.eigenvalues i ≤ A.trace.re := by
  rw [hA.1.trace_eq_sum_eigenvalues]
  simp only [Complex.re_sum, Complex.ofReal_re]
  exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

lemma schatten_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) {p : ℝ} (hp : 0 ≤ p) :
    schattenNorm (ENNReal.ofReal p) X =
      (∑ i, ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i) ^ (p / 2)) ^ (1 / p) := by
  unfold schattenNorm
  rw [if_neg ENNReal.ofReal_ne_top, trace_cfc_herm (Matrix.isHermitian_conjTranspose_mul_self X)]
  simp only [Complex.re_sum, Complex.ofReal_re, ENNReal.toReal_ofReal hp, Real.rpow_eq_pow]

lemma schatten_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ schattenNorm (ENNReal.ofReal p) X := by
  rw [schatten_eq X hp]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg ((Matrix.posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg i) _) _

lemma schatten_le {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) {p : ℝ} (hp : 0 ≤ p)
    {T : ℝ} (hT : (Xᴴ * X).trace.re ≤ T) :
    schattenNorm (ENNReal.ofReal p) X ≤ (Fintype.card ι * T ^ (p / 2)) ^ (1 / p) := by
  rw [schatten_eq X hp]
  have hP := Matrix.posSemidef_conjTranspose_mul_self X
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (hP.eigenvalues_nonneg i) _) _ (by positivity)
  calc ∑ i, ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i) ^ (p / 2)
      ≤ ∑ _i : ι, T ^ (p / 2) := Finset.sum_le_sum fun i _ =>
        Real.rpow_le_rpow (hP.eigenvalues_nonneg i) ((eig_le_trace hP i).trans hT) (by positivity)
    _ = _ := by simp

lemma trace_conjT_le {ι κ : Type*} [Fintype ι] [Fintype κ] (X : Matrix κ ι ℂ) (c : κ → ι → ℝ)
    (hc : ∀ a b, ‖X a b‖ ≤ c a b) : (Xᴴ * X).trace.re ≤ ∑ a, ∑ b, c a b ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have : (star (X a b) * X a b).re = ‖X a b‖ ^ 2 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [this]
  exact pow_le_pow_left₀ (norm_nonneg _) (hc a b) 2

lemma density_diag_le {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (e : ι) : (ρ e e).re ≤ 1 := by
  have h1 : (ρ.trace).re = 1 := by rw [hρ.2]; simp
  rw [← h1, Matrix.trace, Complex.re_sum]
  exact Finset.single_le_sum (f := fun i => (ρ.diag i).re)
    (fun j _ => (Complex.nonneg_iff.1 (hρ.1.diag_nonneg (i := j))).1) (Finset.mem_univ e)

lemma density_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (e f : ι) : ‖ρ e f‖ ≤ 1 := by
  have hdiag : ∀ x, ρ x x = ((ρ x x).re : ℂ) := fun x => by
    have := (Complex.nonneg_iff.1 (hρ.1.diag_nonneg (i := x))).2
    apply Complex.ext <;> simp [← this]
  have hd0 : ∀ x, 0 ≤ (ρ x x).re := fun x => (Complex.nonneg_iff.1 (hρ.1.diag_nonneg (i := x))).1
  by_cases hef : e = f
  · subst hef
    rw [hdiag e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd0 e)]
    exact density_diag_le hρ e
  · have hsub := hρ.1.submatrix ![e, f]
    have hdet := hsub.det_nonneg
    rw [Matrix.det_fin_two] at hdet
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
    have hfe : ρ f e = star (ρ e f) := by rw [← hρ.1.1.apply f e]
    rw [hfe, hdiag e, hdiag f] at hdet
    have key : ‖ρ e f‖ ^ 2 ≤ (ρ e e).re * (ρ f f).re := by
      have h2 : ((ρ e f) * star (ρ e f)) = ((‖ρ e f‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h2, ← Complex.ofReal_mul, ← Complex.ofReal_sub] at hdet
      have := Complex.zero_le_real.1 hdet
      linarith
    have : ‖ρ e f‖ ^ 2 ≤ 1 := key.trans (by
      have := density_diag_le hρ e; have := density_diag_le hρ f
      nlinarith [hd0 e, hd0 f])
    nlinarith [norm_nonneg (ρ e f)]

lemma kraus_entry_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (E : Fin r → Matrix κ ι ℂ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (a b : κ) :
    ‖krausApply E ρ a b‖ ≤ ∑ t, ∑ e, ∑ f, ‖E t a e‖ * ‖E t b f‖ := by
  simp only [krausApply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ => ?_
  simp only [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  rw [norm_mul, norm_mul, norm_star]
  have := density_entry_le hρ f e
  have h1 := norm_nonneg (E t a f); have h2 := norm_nonneg (E t b e)
  nlinarith [mul_nonneg h1 h2, norm_nonneg (ρ f e)]

lemma nu_bdd {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Ψ : Superop ι κ) (hΨ : FiniteKrausCP Ψ) {p : ℝ} (hp : 0 ≤ p) :
    BddAbove {x | ∃ rho : Matrix ι ι ℂ, IsDensityMatrix rho ∧ x = schattenNorm (ENNReal.ofReal p) (Ψ rho)} := by
  obtain ⟨r, E, rfl⟩ := hΨ
  refine ⟨(Fintype.card κ * (∑ a, ∑ b, (∑ t, ∑ e, ∑ f, ‖E t a e‖ * ‖E t b f‖) ^ 2) ^ (p / 2)) ^ (1 / p), ?_⟩
  rintro x ⟨ρ, hρ, rfl⟩
  exact schatten_le _ hp (trace_conjT_le _ _ fun a b => kraus_entry_le E hρ a b)

lemma nu_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Ψ : Superop ι κ) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ nu (ENNReal.ofReal p) Ψ :=
  Real.sSup_nonneg fun x ⟨_, _, hx⟩ => hx ▸ schatten_nonneg _ hp

lemma le_nu {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Ψ : Superop ι κ) (hΨ : FiniteKrausCP Ψ) {p : ℝ} (hp : 0 ≤ p) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : schattenNorm (ENNReal.ofReal p) (Ψ ρ) ≤ nu (ENNReal.ofReal p) Ψ :=
  le_csSup (nu_bdd Ψ hΨ hp) ⟨ρ, hρ, rfl⟩

open Polynomial in
lemma pow_conj_swap {r s : Type*} [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    (A : Matrix r s ℂ) (j : ℕ) : (Aᴴ * A) ^ (j + 1) = Aᴴ * (A * Aᴴ) ^ j * A := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]

open Polynomial in
lemma trace_cfc_swap {r s : Type*} [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    (A : Matrix r s ℂ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (cfc f (Aᴴ * A)).trace = (cfc f (A * Aᴴ)).trace := by
  classical
  obtain ⟨q, hq⟩ := exists_interp ((Matrix.finite_real_spectrum (A := Aᴴ * A)).toFinset ∪
      (Matrix.finite_real_spectrum (A := A * Aᴴ)).toFinset ∪ {0}) f
  rw [cfc_eq_aeval _ (Matrix.isHermitian_conjTranspose_mul_self A) f q (fun x hx => hq x (by simp [hx])),
    cfc_eq_aeval _ (Matrix.isHermitian_mul_conjTranspose_self A) f q (fun x hx => hq x (by simp [hx]))]
  have h0 : q.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero, hq 0 (by simp), hf]
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_smul, Matrix.trace_smul]
  rcases i with _ | j
  · simp [h0]
  · congr 1
    rw [pow_conj_swap, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

lemma schatten_rpow_psd {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hX : X.PosSemidef)
    {p : ℝ} (hp : 0 < p) :
    (schattenNorm (ENNReal.ofReal p) X) ^ p = (cfc (fun x : ℝ => x ^ p) X).trace.re := by
  unfold schattenNorm
  rw [if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  have hXX : Xᴴ * X = X ^ 2 := by rw [hX.1.eq, sq]
  have hc : cfc (fun t : ℝ => t.rpow (p / 2)) (Xᴴ * X) = cfc (fun x : ℝ => x ^ p) X := by
    rw [hXX, ← cfc_comp_pow (fun t : ℝ => t.rpow (p / 2)) 2 X
      ((Real.continuous_rpow_const (by positivity)).continuousOn) hX.1.isSelfAdjoint]
    apply cfc_congr
    intro x hx
    rw [hX.1.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have h0 := hX.eigenvalues_nonneg i
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num; ring_nf
  rw [hc]
  have hT : 0 ≤ (cfc (fun x : ℝ => x ^ p) X).trace.re := by
    rw [trace_cfc_herm hX.1]
    simp only [Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hX.eigenvalues_nonneg i) _
  simp only [Real.rpow_eq_pow]
  rw [← Real.rpow_mul hT, one_div_mul_cancel hp.ne', Real.rpow_one]

lemma trace_cfc_im {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    (f : ℝ → ℝ) : (cfc f X).trace.im = 0 := by
  rw [trace_cfc_herm hX]; simp

lemma cfc_diag_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ} (hG : G.PosSemidef)
    {p : ℝ} (i : ι) : 0 ≤ cfc (fun x : ℝ => x ^ p) G i i := by
  have : (cfc (fun x : ℝ => x ^ p) G).PosSemidef := by
    rw [hG.1.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    apply Matrix.PosSemidef.diagonal
    intro j
    simp only [Pi.zero_apply, Function.comp_apply]
    exact Complex.zero_le_real.2 (Real.rpow_nonneg (hG.eigenvalues_nonneg j) p)
  exact this.diag_nonneg

lemma eq18_lemma {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] (Ψ : Superop k m) (hΨ : FiniteKrausCP Ψ)
    (ρ : Matrix (n × k) (n × k) ℂ) (hρ : IsDensityMatrix ρ) (i : n) (p : ℝ) (hp : 1 ≤ p) :
    sqrtBlockRow (superopTensor (id : Superop n n) Ψ (tau ρ)) i *
          (sqrtBlockRow (superopTensor (id : Superop n n) Ψ (tau ρ)) i)ᴴ =
        Ψ (Matrix.of fun a b => tau ρ (i, a) (i, b)) ∧
      schattenNorm (ENNReal.ofReal p)
          (sqrtBlockRow (superopTensor (id : Superop n n) Ψ (tau ρ)) i *
            (sqrtBlockRow (superopTensor (id : Superop n n) Ψ (tau ρ)) i)ᴴ) ≤
        nu (ENNReal.ofReal p) Ψ := by
  have hM : (superopTensor (id : Superop n n) Ψ (tau ρ)).PosSemidef := kraus_tensor_psd Ψ hΨ (tau_psd hρ.1)
  have hS := sqrt_mul_sqrt_psd hM
  have c1 : sqrtBlockRow (superopTensor (id : Superop n n) Ψ (tau ρ)) i *
          (sqrtBlockRow (superopTensor (id : Superop n n) Ψ (tau ρ)) i)ᴴ =
        Ψ (Matrix.of fun a b => tau ρ (i, a) (i, b)) := by
    ext a b
    have h1 := congrFun (congrFun hS (i, a)) (i, b)
    rw [Matrix.mul_apply] at h1
    simp only [sqrtBlockRow, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    simp only [Matrix.conjTranspose_apply] at h1
    rw [h1]
    obtain ⟨r, E, rfl⟩ := hΨ
    rw [superopTensor_id_kraus]
    simp only [krausApply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, Matrix.of_apply]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, one_mul, mul_one, apply_ite star, star_zero, star_one]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨c1, ?_⟩
  rw [c1]
  have hp0 : (0:ℝ) ≤ p := by linarith
  by_cases hα : alpha ρ i = 0
  · have h0 : (Matrix.of fun a b => tau ρ (i, a) (i, b)) = 0 := by
      ext a b; simp [tau, hα]
    obtain ⟨r, E, rfl⟩ := hΨ
    rw [h0]
    have : krausApply E (0 : Matrix k k ℂ) = 0 := by simp [krausApply]
    rw [this]
    have hz : schattenNorm (ENNReal.ofReal p) (0 : Matrix m m ℂ) = 0 := by
      unfold schattenNorm
      rw [if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0]
      have hp2 : p / 2 ≠ 0 := by positivity
      have hp1 : p⁻¹ ≠ 0 := inv_ne_zero (by linarith)
      simp [Real.rpow_eq_pow, Real.zero_rpow hp2, Real.zero_rpow hp1]
    rw [hz]; exact nu_nonneg _ hp0
  · apply le_nu Ψ hΨ hp0
    have hα0 : 0 < alpha ρ i := lt_of_le_of_ne (alpha_nonneg hρ.1 i) (Ne.symm hα)
    have hsum : (∑ a : k, ρ (i, a) (i, a)) = ((alpha ρ i : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [alpha]
      · simp only [Complex.im_sum, Complex.ofReal_im]
        exact Finset.sum_eq_zero fun a _ => (Complex.nonneg_iff.1 (hρ.1.diag_nonneg (i := (i,a)))).2.symm
    have heq : (Matrix.of fun a b => tau ρ (i, a) (i, b)) =
        (((alpha ρ i)⁻¹ : ℝ) : ℂ) • ρ.submatrix (fun a => (i, a)) (fun a => (i, a)) := by
      ext a b
      simp [tau, Real.sqrt_mul_self hα0.le]
    rw [heq]
    refine ⟨(hρ.1.submatrix _).smul (Complex.zero_le_real.2 (inv_nonneg.2 hα0.le)), ?_⟩
    rw [Matrix.trace_smul]
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    rw [hsum, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hα0.ne', Complex.ofReal_one]

lemma eq2526_lemma {n r s : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] (V : n → Matrix r s ℂ) (G : Matrix n n ℂ) (hG : G.PosSemidef)
    (p : ℝ) (hp : 1 ≤ p) :
    cfc (fun x : ℝ => x ^ p) ((blockDiag V)ᴴ * blockDiag V) =
        blockDiag (fun i => cfc (fun x : ℝ => x ^ p) ((V i)ᴴ * V i)) ∧
      cfc (fun x : ℝ => x ^ p) (G ⊗ₖ (1 : Matrix s s ℂ)) =
        cfc (fun x : ℝ => x ^ p) G ⊗ₖ (1 : Matrix s s ℂ) ∧
      (cfc (fun x : ℝ => x ^ p) ((blockDiag V)ᴴ * blockDiag V) *
          cfc (fun x : ℝ => x ^ p) (G ⊗ₖ (1 : Matrix s s ℂ))).trace =
        ∑ i, (cfc (fun x : ℝ => x ^ p) ((V i)ᴴ * V i)).trace * cfc (fun x : ℝ => x ^ p) G i i := by
  set f : ℝ → ℝ := fun x => x ^ p
  have hVV : (blockDiag V)ᴴ * blockDiag V = blockDiag (fun i => (V i)ᴴ * V i) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [blockDiag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have c1 : cfc f ((blockDiag V)ᴴ * blockDiag V) = blockDiag (fun i => cfc f ((V i)ᴴ * V i)) := by
    rw [hVV]
    have hH : ∀ i, ((V i)ᴴ * V i).IsHermitian := fun i => Matrix.isHermitian_conjTranspose_mul_self _
    have hB : (blockDiag (fun i => (V i)ᴴ * V i)).IsHermitian := by
      rw [← hVV]; exact Matrix.isHermitian_conjTranspose_mul_self _
    classical
    obtain ⟨q, hq⟩ := exists_interp ((Matrix.finite_real_spectrum (A := blockDiag (fun i => (V i)ᴴ * V i))).toFinset ∪
      Finset.univ.biUnion fun i => (Matrix.finite_real_spectrum (A := (V i)ᴴ * V i)).toFinset) f
    rw [cfc_eq_aeval _ hB f q (fun x hx => hq x (by simp [hx]))]
    have : ∀ i, cfc f ((V i)ᴴ * V i) = aeval ((V i)ᴴ * V i) q := fun i =>
      cfc_eq_aeval _ (hH i) f q (fun x hx => hq x (by simp; right; exact ⟨i, hx⟩))
    simp_rw [this]
    have h2 := aeval_algHom_apply (blockDiagAlgHom n s) (fun i => (V i)ᴴ * V i) q
    rw [aeval_pi_apply] at h2
    exact h2
  have c2 : cfc f (G ⊗ₖ (1 : Matrix s s ℂ)) = cfc f G ⊗ₖ (1 : Matrix s s ℂ) := by
    have hB : (G ⊗ₖ (1 : Matrix s s ℂ)).IsHermitian := by
      have := hG.1; unfold Matrix.IsHermitian at *; rw [Matrix.conjTranspose_kronecker, this]; simp
    classical
    obtain ⟨q, hq⟩ := exists_interp ((Matrix.finite_real_spectrum (A := G ⊗ₖ (1 : Matrix s s ℂ))).toFinset ∪
      (Matrix.finite_real_spectrum (A := G)).toFinset) f
    rw [cfc_eq_aeval _ hB f q (fun x hx => hq x (by simp [hx])),
      cfc_eq_aeval _ hG.1 f q (fun x hx => hq x (by simp [hx]))]
    exact (aeval_algHom_apply (kronOneAlgHom n s) G q)
  refine ⟨c1, c2, ?_⟩
  rw [c1, c2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, blockDiag, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  simp [ite_mul]

theorem solution {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] (Φ : Superop n n) (hΦ : IsDiagonalMap Φ)
    (Ψ : Superop k m) (hΨ : FiniteKrausCP Ψ)
    (ρ : Matrix (n × k) (n × k) ℂ) (hρ : IsDensityMatrix ρ) (p : ℝ) (hp : 1 ≤ p) :
    let V : Matrix (n × m) (n × (n × m)) ℂ :=
      blockDiag (sqrtBlockRow (superopTensor (id : Superop n n) Ψ (tau ρ)))
    let K : Matrix (n × (n × m)) (n × (n × m)) ℂ :=
      Φ (weightMatrix ρ) ⊗ₖ (1 : Matrix (n × m) (n × m) ℂ)
    (cfc (fun x : ℝ => x ^ p) (Vᴴ * V) * cfc (fun x : ℝ => x ^ p) K).trace.re ≤
        ∑ i, nu (ENNReal.ofReal p) Ψ ^ p *
          (cfc (fun x : ℝ => x ^ p) (Φ (weightMatrix ρ)) i i).re ∧
      ∑ i, nu (ENNReal.ofReal p) Ψ ^ p *
          (cfc (fun x : ℝ => x ^ p) (Φ (weightMatrix ρ)) i i).re =
        nu (ENNReal.ofReal p) Ψ ^ p *
          (cfc (fun x : ℝ => x ^ p) (Φ (weightMatrix ρ))).trace.re := by
  intro V K
  have hp0 : (0:ℝ) < p := by linarith
  have hG : (Φ (weightMatrix ρ)).PosSemidef := by
    obtain ⟨C, hC, hCe⟩ := hΦ
    rw [hCe]
    apply hC.hadamard
    have : weightMatrix ρ = Matrix.vecMulVec (fun i => ((Real.sqrt (alpha ρ i) : ℝ) : ℂ))
        (star (fun i => ((Real.sqrt (alpha ρ i) : ℝ) : ℂ))) := by
      ext i j
      simp [weightMatrix, Matrix.vecMulVec_apply, Real.sqrt_mul (alpha_nonneg hρ.1 i)]
    rw [this]; exact Matrix.posSemidef_vecMulVec_self_star _
  refine ⟨?_, ?_⟩
  · have h3 := (eq2526_lemma (sqrtBlockRow (superopTensor (id : Superop n n) Ψ (tau ρ)))
      (Φ (weightMatrix ρ)) hG p hp).2.2
    simp only [V, K]
    rw [h3, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    set W := sqrtBlockRow (superopTensor (id : Superop n n) Ψ (tau ρ)) i
    have hd := cfc_diag_nonneg hG (p := p) i
    have hdim : (cfc (fun x : ℝ => x ^ p) (Φ (weightMatrix ρ)) i i).im = 0 := (Complex.nonneg_iff.1 hd).2.symm
    have hdre : 0 ≤ (cfc (fun x : ℝ => x ^ p) (Φ (weightMatrix ρ)) i i).re := (Complex.nonneg_iff.1 hd).1
    rw [Complex.mul_re, hdim, mul_zero, sub_zero]
    apply mul_le_mul_of_nonneg_right _ hdre
    have hf0 : (fun x : ℝ => x ^ p) 0 = 0 := by simp [Real.zero_rpow hp0.ne']
    rw [trace_cfc_swap W _ hf0, ← schatten_rpow_psd (Matrix.posSemidef_self_mul_conjTranspose W) hp0]
    exact Real.rpow_le_rpow (schatten_nonneg _ hp0.le) (eq18_lemma Ψ hΨ ρ hρ i p hp).2 hp0.le
  · rw [Matrix.trace, Complex.re_sum, Finset.mul_sum]
    rfl
