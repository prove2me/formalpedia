-- Prove2me | solution 1 for KingDiagonal.eq_22
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:36:11.839729+00:00
-- url     : https://prove2.me/submissions/e81f8ba4-f824-46d3-891d-81a62732041c

import Mathlib
import Definitions.hex_6b.hex_92.Def_QAlgorithms_Papers_Independent_Claimed50_P48
import Definitions.hex_e0.hex_26.Def_KingDiagonal_IsDiagonalMap
import Definitions.hex_4d.hex_8b.Def_KingDiagonal_weightMatrix
import Definitions.hex_6f.hex_6b.Def_KingDiagonal_tau
import Definitions.hex_d3.hex_a4.Def_KingDiagonal_sqrtBlockRow
import Definitions.hex_3d.hex_61.Def_KingDiagonal_blockDiag

open QAlgorithms QAlgorithms.Papers.Independent.Claimed50.P48
open KingDiagonal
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

theorem solution {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] (Φ : Superop n n) (hΦ : IsDiagonalMap Φ)
    (Ψ : Superop k m) (hΨ : FiniteKrausCP Ψ)
    (ρ : Matrix (n × k) (n × k) ℂ) (hρ : IsDensityMatrix ρ) :
    let V : Matrix (n × m) (n × (n × m)) ℂ :=
      blockDiag (sqrtBlockRow (superopTensor (id : Superop n n) Ψ (tau ρ)))
    let K : Matrix (n × (n × m)) (n × (n × m)) ℂ :=
      Φ (weightMatrix ρ) ⊗ₖ (1 : Matrix (n × m) (n × m) ℂ)
    superopTensor Φ Ψ ρ = V * K * Vᴴ := by
  intro V K
  rw [eq15_lemma Φ hΦ Ψ ρ hρ]
  have hM : (superopTensor (id : Superop n n) Ψ (tau ρ)).PosSemidef := kraus_tensor_psd Ψ hΨ (tau_psd hρ.1)
  have hS := sqrt_mul_sqrt_psd hM
  set M := superopTensor (id : Superop n n) Ψ (tau ρ)
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.hadamard_apply, Matrix.kroneckerMap_apply, ← hS]
  simp only [V, K, blockDiag, sqrtBlockRow, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, mul_one, apply_ite star, star_zero, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Prod.mk.injEq, ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring
