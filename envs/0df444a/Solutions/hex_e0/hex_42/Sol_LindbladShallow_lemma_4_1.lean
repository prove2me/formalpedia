-- Prove2me | solution 1 for LindbladShallow.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:54:07.331999+00:00
-- url     : https://prove2.me/submissions/a55524db-6cca-41ef-9f4f-aa752117b1a7

import Mathlib
import Definitions.hex_f9.hex_60.Def_LindbladShallow_dnorm
import Definitions.hex_d2.hex_56.Def_LindbladShallow_transducer

open scoped Matrix ComplexOrder

open LindbladShallow

namespace L41

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem msqrt_isHermitian (A : Matrix ι ι ℂ) : (msqrt A).IsHermitian := by
  have : IsSelfAdjoint (cfc Real.sqrt A) := cfc_predicate _ _
  exact this

theorem msqrt_mul_self (A : Matrix ι ι ℂ) (hA : A.PosSemidef) : msqrt A * msqrt A = A := by
  unfold msqrt
  have hsa : IsSelfAdjoint A := hA.isHermitian
  rw [← cfc_mul Real.sqrt Real.sqrt A]
  conv_rhs => rw [← cfc_id' ℝ A]
  apply cfc_congr
  intro x hx
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  simp [Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]

theorem msqrt_commute (A B : Matrix ι ι ℂ) (h : Commute A B) : Commute (msqrt A) B :=
  h.cfc_real Real.sqrt

theorem one_sub_sq_posSemidef (K : Matrix ι ι ℂ) (hK : K.IsHermitian) (hKn : opNorm K ≤ 1 / 2) :
    (1 - K * K).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hK.eq]
  · intro x
    have hbound : ‖(EuclideanSpace.equiv ι ℂ).symm (K *ᵥ x)‖ ≤ opNorm K * ‖(EuclideanSpace.equiv ι ℂ).symm x‖ :=
      Matrix.l2_opNorm_mulVec K ((EuclideanSpace.equiv ι ℂ).symm x)
    have key : ∀ v : ι → ℂ, star v ⬝ᵥ v = ((‖(EuclideanSpace.equiv ι ℂ).symm v‖ ^ 2 : ℝ) : ℂ) := by
      intro v
      rw [EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [Complex.conj_mul']
    have hexp : star x ⬝ᵥ ((1 - K * K) *ᵥ x) = star x ⬝ᵥ x - star (K *ᵥ x) ⬝ᵥ (K *ᵥ x) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.star_mulVec, hK.eq]
    rw [hexp, key, key, ← Complex.ofReal_sub, Complex.zero_le_real]
    have h1 : ‖(EuclideanSpace.equiv ι ℂ).symm (K *ᵥ x)‖ ≤ (1 / 2) * ‖(EuclideanSpace.equiv ι ℂ).symm x‖ :=
      hbound.trans (mul_le_mul_of_nonneg_right hKn (norm_nonneg _))
    have h0 := norm_nonneg ((EuclideanSpace.equiv ι ℂ).symm (K *ᵥ x))
    have h0' := norm_nonneg ((EuclideanSpace.equiv ι ℂ).symm x)
    nlinarith

theorem transO_conjTranspose (K : Matrix ι ι ℂ) (hK : K.IsHermitian) : (transO K)ᴴ = transO K := by
  unfold transO
  rw [Matrix.fromBlocks_conjTranspose, hK.eq, (msqrt_isHermitian _).eq, Matrix.conjTranspose_neg,
    hK.eq]

theorem transO_mul_self (K : Matrix ι ι ℂ) (hK : K.IsHermitian) (hKn : opNorm K ≤ 1 / 2) :
    transO K * transO K = 1 := by
  unfold transO
  rw [Matrix.fromBlocks_multiply]
  have hr : msqrt (1 - K * K) * msqrt (1 - K * K) = 1 - K * K :=
    msqrt_mul_self _ (one_sub_sq_posSemidef K hK hKn)
  have hc : msqrt (1 - K * K) * K = K * msqrt (1 - K * K) := by
    have h1 : Commute (1 - K * K) K := by
      show (1 - K * K) * K = K * (1 - K * K)
      simp [sub_mul, mul_sub, mul_assoc]
    exact (msqrt_commute _ _ h1).eq
  rw [← Matrix.fromBlocks_one]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, hr, hc]
  congr 1 <;> abel

theorem q0_conjTranspose_mul : (q0 : Matrix (ι ⊕ ι) ι ℂ)ᴴ * (q0 : Matrix (ι ⊕ ι) ι ℂ) = 1 := by
  unfold q0
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  simp

theorem q0_conj_O_q0 (K : Matrix ι ι ℂ) :
    (q0 : Matrix (ι ⊕ ι) ι ℂ)ᴴ * transO K * (q0 : Matrix (ι ⊕ ι) ι ℂ) = K := by
  unfold q0 transO
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows]
  simp

/-- `1 + iH` is invertible for Hermitian `H`. -/
theorem det_one_add_I_smul (H : Matrix ι ι ℂ) (hH : Hᴴ = H) :
    IsUnit (1 + Complex.I • H).det := by
  have hpd : (1 + Hᴴ * H).PosDef := Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self H)
  have hprod : (1 + Complex.I • H)ᴴ * (1 + Complex.I • H) = 1 + Hᴴ * H := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hH]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_add, Complex.star_def, Complex.conj_I]
    have : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [this, one_smul, neg_smul]
    abel
  have hdet : ((1 + Complex.I • H)ᴴ * (1 + Complex.I • H)).det ≠ 0 := by
    rw [hprod]; exact hpd.det_pos.ne'
  rw [Matrix.det_mul] at hdet
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet)

theorem cayley_unitary (H : Matrix ι ι ℂ) (hH : Hᴴ = H) :
    (1 - Complex.I • H) * (1 + Complex.I • H)⁻¹ ∈ Matrix.unitaryGroup ι ℂ := by
  have hD := det_one_add_I_smul H hH
  have hM : IsUnit (1 - Complex.I • H).det := by
    have := det_one_add_I_smul (-H) (by rw [Matrix.conjTranspose_neg, hH])
    simpa [sub_eq_add_neg] using this
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_nonsing_inv]
  have hDH : (1 + Complex.I • H)ᴴ = 1 - Complex.I • H := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hH]
    simp [Complex.star_def, Complex.conj_I, sub_eq_add_neg]
  have hMH : (1 - Complex.I • H)ᴴ = 1 + Complex.I • H := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hH]
    simp [Complex.star_def, Complex.conj_I, sub_eq_add_neg]
  have hcomm : (1 + Complex.I • H) * (1 - Complex.I • H) = (1 - Complex.I • H) * (1 + Complex.I • H) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_add, smul_sub]
    abel
  rw [hDH, hMH]
  calc (1 - Complex.I • H)⁻¹ * (1 + Complex.I • H) * ((1 - Complex.I • H) * (1 + Complex.I • H)⁻¹)
      = (1 - Complex.I • H)⁻¹ * ((1 + Complex.I • H) * (1 - Complex.I • H)) * (1 + Complex.I • H)⁻¹ := by
        simp only [mul_assoc]
    _ = (1 - Complex.I • H)⁻¹ * ((1 - Complex.I • H) * (1 + Complex.I • H)) * (1 + Complex.I • H)⁻¹ := by
        rw [hcomm]
    _ = ((1 - Complex.I • H)⁻¹ * (1 - Complex.I • H)) * ((1 + Complex.I • H) * (1 + Complex.I • H)⁻¹) := by
        simp only [mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hM, Matrix.mul_nonsing_inv _ hD, one_mul]

theorem R_unitary (t b : Matrix ι ι ℂ) (q : Matrix (ι ⊕ ι) ι ℂ) (htH : tᴴ = t) (hbH : bᴴ = b)
    (htb : t * b = b * t) (htt : t * t + b * b = 1) (hq : qᴴ * q = 1) :
    Matrix.fromBlocks t ((-Complex.I) • (b * qᴴ)) (q * b)
      (Complex.I • ((1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - q * qᴴ + q * t * qᴴ)) ∈
        Matrix.unitaryGroup (ι ⊕ (ι ⊕ ι)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply,
    show (1 : Matrix (ι ⊕ (ι ⊕ ι)) (ι ⊕ (ι ⊕ ι)) ℂ) = Matrix.fromBlocks 1 0 0 1 from
      Matrix.fromBlocks_one.symm]
  have hbb : b * b = 1 - t * t := by rw [← htt]; abel
  have hbb' : ∀ X : Matrix ι (ι ⊕ ι) ℂ, b * (b * X) = X - t * (t * X) := fun X => by
    rw [← Matrix.mul_assoc, hbb, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hq1 : ∀ X : Matrix ι ι ℂ, qᴴ * (q * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hq, Matrix.one_mul]
  have hq2 : ∀ X : Matrix ι (ι ⊕ ι) ℂ, qᴴ * (q * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hq, Matrix.one_mul]
  have htb' : ∀ X : Matrix ι (ι ⊕ ι) ℂ, t * (b * X) = b * (t * X) := fun X => by
    rw [← Matrix.mul_assoc, htb, Matrix.mul_assoc]
  have htb'' : ∀ X : Matrix ι ι ℂ, t * (b * X) = b * (t * X) := fun X => by
    rw [← Matrix.mul_assoc, htb, Matrix.mul_assoc]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, htH, hbH,
    Complex.star_def, Complex.conj_I, map_neg, neg_neg]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_add, smul_sub, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one,
    hq1, hq2, htb', htb'', htb, hbb, hbb', mul_neg, neg_mul, neg_neg, Complex.I_mul_I, neg_smul,
    one_smul, Matrix.neg_mul, Matrix.mul_neg, smul_neg]
  congr 1 <;> abel

theorem top_id (A t b s K Θ D E : Matrix ι ι ℂ)
    (hAt : A * t = 1 - Θ) (hAb : A * b = (2 : ℂ) • s) (hss : s * s = Θ) (hA : A = 1 + Θ)
    (hcA : ∀ X Y : Matrix ι ι ℂ, A * X = A * Y → X = Y)
    (hcD : ∀ X Y : Matrix ι ι ℂ, X * D = Y * D → X = Y)
    (hD : D = 1 + Complex.I • (s * K * s)) (hED : E * D = 1) :
    t + b * (s * E) - Complex.I • (b * (K * (s * E))) = (1 - Complex.I • (s * K * s)) * E := by
  apply hcD
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hED, Matrix.mul_one]
  apply hcA
  have hAt' : ∀ X : Matrix ι ι ℂ, A * (t * X) = (1 - Θ) * X := fun X => by
    rw [← Matrix.mul_assoc, hAt]
  have hAb' : ∀ X : Matrix ι ι ℂ, A * (b * X) = s * X + s * X := fun X => by
    rw [← Matrix.mul_assoc, hAb, two_smul, Matrix.add_mul]
  have hss' : ∀ X : Matrix ι ι ℂ, s * (s * X) = Θ * X := fun X => by
    rw [← Matrix.mul_assoc, hss]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, hAt', hAb', Matrix.mul_one]
  subst hD hA
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, hss', hss, smul_smul, smul_add,
    smul_sub]
  abel

theorem bot_id (A t b s K Θ D E : Matrix ι ι ℂ) (O : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (q : Matrix (ι ⊕ ι) ι ℂ)
    (hAt : A * t = 1 - Θ) (hAb : A * b = (2 : ℂ) • s) (hss : s * s = Θ) (hA : A = 1 + Θ)
    (hcA : ∀ X Y : Matrix ι ι ℂ, A * X = A * Y → X = Y)
    (hD : D = 1 + Complex.I • (s * K * s)) (hDE : D * E = 1)
    (hq : qᴴ * q = 1) (hOO : O * O = 1) (hqOq : qᴴ * O * q = K) :
    q * b + Complex.I • ((1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - q * qᴴ + q * t * qᴴ) *
        (O * ((1 + Complex.I • O) * q * s * E)) =
      (1 + Complex.I • O) * q * s * E := by
  have hss' : ∀ X : Matrix ι ι ℂ, s * (s * X) = Θ * X := fun X => by
    rw [← Matrix.mul_assoc, hss]
  have hbD : b * D = s + t * s + Complex.I • (K * s) - Complex.I • (t * (K * s)) := by
    apply hcA
    have hAt' : ∀ X : Matrix ι ι ℂ, A * (t * X) = (1 - Θ) * X := fun X => by
      rw [← Matrix.mul_assoc, hAt]
    have hAb' : ∀ X : Matrix ι ι ℂ, A * (b * X) = s * X + s * X := fun X => by
      rw [← Matrix.mul_assoc, hAb, two_smul, Matrix.add_mul]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, hAt', hAb']
    subst hD hA
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, hss', hss, smul_smul, smul_add,
      smul_sub]
    abel
  have hb : b = (s + t * s + Complex.I • (K * s) - Complex.I • (t * (K * s))) * E := by
    rw [← hbD, Matrix.mul_assoc, hDE, Matrix.mul_one]
  rw [hb]
  have hq1 : ∀ X : Matrix ι ι ℂ, qᴴ * (q * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hq, Matrix.one_mul]
  have hqOq1 : ∀ X : Matrix ι ι ℂ, qᴴ * (O * (q * X)) = K * X := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hqOq]
  have hOO1 : ∀ X : Matrix (ι ⊕ ι) ι ℂ, O * (O * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hOO, Matrix.one_mul]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, hq1, hqOq1, hOO1, smul_smul,
    smul_add, smul_sub, Complex.I_mul_I, neg_smul, one_smul]
  abel

theorem gamma_id (O : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (q : Matrix (ι ⊕ ι) ι ℂ) (s E Θ : Matrix ι ι ℂ)
    (hOH : Oᴴ = O) (hOO : O * O = 1) (hq : qᴴ * q = 1) (hsH : sᴴ = s) (hss : s * s = Θ) :
    ((1 + Complex.I • O) * q * s * E)ᴴ * ((1 + Complex.I • O) * q * s * E) =
      (2 : ℂ) • (Eᴴ * Θ * E) := by
  have hq1 : ∀ X : Matrix ι ι ℂ, qᴴ * (q * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hq, Matrix.one_mul]
  have hOO1 : ∀ X : Matrix (ι ⊕ ι) ι ℂ, O * (O * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hOO, Matrix.one_mul]
  have hss' : ∀ X : Matrix ι ι ℂ, s * (s * X) = Θ * X := fun X => by
    rw [← Matrix.mul_assoc, hss]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hOH, hsH, Complex.star_def, Complex.conj_I]
  rw [two_smul]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, hq1, hOO1, hss', smul_smul,
    smul_add, smul_sub, Complex.I_mul_I, neg_smul, one_smul, mul_neg, neg_mul, neg_neg,
    Matrix.neg_mul, Matrix.mul_neg, smul_neg]
  abel

end L41

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (K Θ : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (hKn : opNorm K ≤ 1 / 2) (hΘ : Θ.PosSemidef) (hΘI : (1 - Θ).PosSemidef) :
    transS K Θ ∈ Matrix.unitaryGroup (ι ⊕ (ι ⊕ ι)) ℂ ∧
      transV K Θ ∈ Matrix.unitaryGroup ι ℂ ∧
      transS K Θ * Matrix.fromRows 1 (transGamma K Θ) =
        Matrix.fromRows (transV K Θ) (transGamma K Θ) ∧
      Matrix.conjTranspose (transGamma K Θ) * transGamma K Θ =
        (2 : ℂ) • (Matrix.conjTranspose (transD K Θ)⁻¹ * Θ * (transD K Θ)⁻¹) := by
  -- facts about `Θ`, `√Θ` and `A = I + Θ`
  have hΘH : Θᴴ = Θ := hΘ.isHermitian.eq
  have hsH : (msqrt Θ)ᴴ = msqrt Θ := (L41.msqrt_isHermitian Θ).eq
  have hss : msqrt Θ * msqrt Θ = Θ := L41.msqrt_mul_self Θ hΘ
  have hsΘ : msqrt Θ * Θ = Θ * msqrt Θ := (L41.msqrt_commute Θ Θ (Commute.refl Θ)).eq
  have hApd : (1 + Θ).PosDef := Matrix.PosDef.one.add_posSemidef hΘ
  have hAdet : IsUnit (1 + Θ).det := isUnit_iff_ne_zero.mpr hApd.det_pos.ne'
  have hAAi : (1 + Θ) * (1 + Θ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hAdet
  have hAiA : (1 + Θ)⁻¹ * (1 + Θ) = 1 := Matrix.nonsing_inv_mul _ hAdet
  have hAiH : ((1 + Θ)⁻¹)ᴴ = (1 + Θ)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hΘH]
  have comm_inv : ∀ X : Matrix ι ι ℂ, X * (1 + Θ) = (1 + Θ) * X →
      X * (1 + Θ)⁻¹ = (1 + Θ)⁻¹ * X := by
    intro X hX
    calc X * (1 + Θ)⁻¹ = ((1 + Θ)⁻¹ * (1 + Θ)) * X * (1 + Θ)⁻¹ := by rw [hAiA, Matrix.one_mul]
      _ = (1 + Θ)⁻¹ * ((1 + Θ) * X) * (1 + Θ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (1 + Θ)⁻¹ * (X * (1 + Θ)) * (1 + Θ)⁻¹ := by rw [hX]
      _ = (1 + Θ)⁻¹ * X * ((1 + Θ) * (1 + Θ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (1 + Θ)⁻¹ * X := by rw [hAAi, Matrix.mul_one]
  have hsAi : msqrt Θ * (1 + Θ)⁻¹ = (1 + Θ)⁻¹ * msqrt Θ :=
    comm_inv _ (by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hsΘ])
  have h1Θ : (1 - Θ) * (1 + Θ) = (1 + Θ) * (1 - Θ) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul]
    abel
  have h1ΘAi : (1 - Θ) * (1 + Θ)⁻¹ = (1 + Θ)⁻¹ * (1 - Θ) := comm_inv _ h1Θ
  have cancelA : ∀ X Y : Matrix ι ι ℂ, (1 + Θ) * X = (1 + Θ) * Y → X = Y := by
    intro X Y h
    have := congrArg (fun Z => (1 + Θ)⁻¹ * Z) h
    simpa only [← mul_assoc, hAiA, one_mul] using this
  have cancelAA : ∀ X Y : Matrix ι ι ℂ, (1 + Θ) * X * (1 + Θ) = (1 + Θ) * Y * (1 + Θ) → X = Y := by
    intro X Y h
    have h2 : (1 + Θ)⁻¹ * ((1 + Θ) * X * (1 + Θ)) * (1 + Θ)⁻¹ =
        (1 + Θ)⁻¹ * ((1 + Θ) * Y * (1 + Θ)) * (1 + Θ)⁻¹ := by rw [h]
    have e : ∀ Z : Matrix ι ι ℂ, (1 + Θ)⁻¹ * ((1 + Θ) * Z * (1 + Θ)) * (1 + Θ)⁻¹ = Z := fun Z => by
      calc (1 + Θ)⁻¹ * ((1 + Θ) * Z * (1 + Θ)) * (1 + Θ)⁻¹
          = ((1 + Θ)⁻¹ * (1 + Θ)) * Z * ((1 + Θ) * (1 + Θ)⁻¹) := by simp only [mul_assoc]
        _ = Z := by rw [hAiA, hAAi, one_mul, mul_one]
    rwa [e, e] at h2
  -- `t` and `b`
  have hAt : (1 + Θ) * transT Θ = 1 - Θ := by
    unfold transT
    rw [← Matrix.mul_assoc, ← h1Θ, Matrix.mul_assoc, hAAi, Matrix.mul_one]
  have htA : transT Θ * (1 + Θ) = 1 - Θ := by
    unfold transT
    rw [Matrix.mul_assoc, hAiA, Matrix.mul_one]
  have hAb : (1 + Θ) * transB Θ = (2 : ℂ) • msqrt Θ := by
    unfold transB
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      show (1 + Θ) * msqrt Θ = msqrt Θ * (1 + Θ) by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hsΘ],
      Matrix.mul_assoc, hAAi, Matrix.mul_one]
  have hbA : transB Θ * (1 + Θ) = (2 : ℂ) • msqrt Θ := by
    unfold transB
    rw [Matrix.mul_assoc, hAiA, Matrix.mul_one]
  have htH : (transT Θ)ᴴ = transT Θ := by
    unfold transT
    rw [Matrix.conjTranspose_mul, hAiH, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hΘH,
      h1ΘAi]
  have hbH : (transB Θ)ᴴ = transB Θ := by
    unfold transB
    rw [Matrix.conjTranspose_mul, hAiH, Matrix.conjTranspose_smul, hsH, Matrix.mul_smul, ← hsAi,
      Matrix.smul_mul]
    congr 1
    simp
  have htb : transT Θ * transB Θ = transB Θ * transT Θ := by
    apply cancelAA
    rw [show (1 + Θ) * (transT Θ * transB Θ) * (1 + Θ) = ((1 + Θ) * transT Θ) * (transB Θ * (1 + Θ)) by
        simp only [Matrix.mul_assoc],
      show (1 + Θ) * (transB Θ * transT Θ) * (1 + Θ) = ((1 + Θ) * transB Θ) * (transT Θ * (1 + Θ)) by
        simp only [Matrix.mul_assoc], hAt, htA, hAb, hbA]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, hsΘ, smul_sub]
  have htt : transT Θ * transT Θ + transB Θ * transB Θ = 1 := by
    apply cancelAA
    rw [show (1 + Θ) * (transT Θ * transT Θ + transB Θ * transB Θ) * (1 + Θ) =
        ((1 + Θ) * transT Θ) * (transT Θ * (1 + Θ)) + ((1 + Θ) * transB Θ) * (transB Θ * (1 + Θ)) by
        simp only [mul_add, add_mul, mul_assoc]; abel, hAt, htA, hAb, hbA]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hss]
    rw [show ((2 : ℂ) * 2) • Θ = Θ + Θ + Θ + Θ by
      rw [show ((2 : ℂ) * 2) = 1 + 1 + 1 + 1 by norm_num]
      simp only [add_smul, one_smul]]
    abel
  -- `O`, `q₀`
  have hOH := L41.transO_conjTranspose K hK
  have hOO := L41.transO_mul_self K hK hKn
  have hq := L41.q0_conjTranspose_mul (ι := ι)
  have hqOq := L41.q0_conj_O_q0 K
  -- `H`, `D`
  have hHH : (transH K Θ)ᴴ = transH K Θ := by
    unfold transH
    simp only [Matrix.conjTranspose_mul, hsH, hK.eq, Matrix.mul_assoc]
  have hDdet : IsUnit (transD K Θ).det := L41.det_one_add_I_smul _ hHH
  have hDE : transD K Θ * (transD K Θ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hDdet
  have hED : (transD K Θ)⁻¹ * transD K Θ = 1 := Matrix.nonsing_inv_mul _ hDdet
  have cancelD : ∀ X Y : Matrix ι ι ℂ, X * transD K Θ = Y * transD K Θ → X = Y := by
    intro X Y h
    have := congrArg (fun Z => Z * (transD K Θ)⁻¹) h
    simpa only [Matrix.mul_assoc, hDE, Matrix.mul_one] using this
  have hDdef : transD K Θ = 1 + Complex.I • (msqrt Θ * K * msqrt Θ) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `S_Θ` is unitary
    unfold transS
    refine (Matrix.unitaryGroup (ι ⊕ (ι ⊕ ι)) ℂ).mul_mem ?_ ?_
    · unfold transR
      exact L41.R_unitary (transT Θ) (transB Θ) q0 htH hbH htb htt hq
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply]
      simp [hOH, hOO]
  · -- `V_Θ` is unitary
    unfold transV
    exact L41.cayley_unitary _ hHH
  · -- the transducer identity
    have hmain : transS K Θ * Matrix.fromRows (1 : Matrix ι ι ℂ) (transGamma K Θ) =
        Matrix.fromRows (transV K Θ) (transGamma K Θ) := by
      unfold transS transR
      rw [Matrix.mul_assoc, Matrix.fromBlocks_mul_fromRows, Matrix.fromBlocks_mul_fromRows]
      simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
      congr 1
      · -- public block
        unfold transGamma transV transH
        have hq1 : ∀ X : Matrix ι ι ℂ,
            (q0 : Matrix (ι ⊕ ι) ι ℂ)ᴴ * ((q0 : Matrix (ι ⊕ ι) ι ℂ) * X) = X := fun X => by
          rw [← Matrix.mul_assoc, hq, Matrix.one_mul]
        have hqOq1 : ∀ X : Matrix ι ι ℂ,
            (q0 : Matrix (ι ⊕ ι) ι ℂ)ᴴ * (transO K * ((q0 : Matrix (ι ⊕ ι) ι ℂ) * X)) = K * X :=
          fun X => by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hqOq]
        have hOO1 : ∀ X : Matrix (ι ⊕ ι) ι ℂ, transO K * (transO K * X) = X := fun X => by
          rw [← Matrix.mul_assoc, hOO, Matrix.one_mul]
        have htop := L41.top_id (1 + Θ) (transT Θ) (transB Θ) (msqrt Θ) K Θ (transD K Θ)
          (transD K Θ)⁻¹ hAt hAb hss rfl cancelA cancelD hDdef hED
        rw [← htop]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
          Matrix.one_mul, hq1, hqOq1, hOO1, smul_add, smul_smul, Complex.I_mul_I, neg_smul, one_smul,
          mul_neg, neg_mul, neg_neg, Matrix.neg_mul, Matrix.mul_neg, smul_neg]
        abel
      · -- private block
        unfold transGamma
        exact L41.bot_id (1 + Θ) (transT Θ) (transB Θ) (msqrt Θ) K Θ (transD K Θ)
          (transD K Θ)⁻¹ (transO K) q0 hAt hAb hss rfl cancelA hDdef hDE hq hOO hqOq
    exact hmain
  · -- `γ†γ = 2 D^{-†} Θ D^{-1}`
    unfold transGamma
    exact L41.gamma_id (transO K) q0 (msqrt Θ) (transD K Θ)⁻¹ Θ hOH hOO hq hsH hss
