-- Prove2me | solution 1 for LatticeLindbladSim.lemma_3_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:22:30.271671+00:00
-- url     : https://prove2.me/submissions/55fd20e1-d478-467c-92ef-0193c73e32bb

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation
import Definitions.hex_29.hex_26.Def_LatticeLindbladSim_Collision
import Theorems.hex_b5.hex_7a.Thm_LatticeLindbladSim_lemma_3_11

set_option autoImplicit false

open Matrix
open scoped Matrix Kronecker ComplexOrder

open LatticeLindbladSim

namespace L312Aux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `P ⊗ |a⟩⟨a|` is positive semidefinite when `P` is. -/
lemma psd_kron_single (P : Matrix ι ι ℂ) (hP : P.PosSemidef) (a : Fin 2) :
    (P ⊗ₖ Matrix.single a a (1 : ℂ)).PosSemidef := by
  set B : Matrix ι (ι × Fin 2) ℂ := Matrix.of fun i q => if i = q.1 ∧ q.2 = a then 1 else 0 with hB
  have e : P ⊗ₖ Matrix.single a a (1 : ℂ) = Bᴴ * P * B := by
    ext ⟨i, b⟩ ⟨j, c⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hB,
      Matrix.of_apply, Matrix.single_apply]
    by_cases hb : b = a
    · by_cases hc : c = a
      · subst hb; subst hc; simp
      · subst hb
        have hc' : ¬ b = c := fun h => hc h.symm
        simp [hc, hc']
    · have hb' : ¬ a = b := fun h => hb h.symm
      simp [hb, hb']
  rw [e]
  exact hP.conjTranspose_mul_mul_same B

/-- `1 - f(H)† f(H)` is positive semidefinite when `|f| ≤ 1` on the spectrum of `H`. -/
lemma one_sub_cfc_psd (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ k, f (hH.eigenvalues k) ^ 2 ≤ 1) :
    (1 - (cfc f H)ᴴ * cfc f H).PosSemidef := by
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  set D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ f ∘ hH.eigenvalues) with hD
  have hDD : 1 - Dᴴ * D = diagonal fun k => (((1 - f (hH.eigenvalues k) ^ 2 : ℝ)) : ℂ) := by
    rw [hD, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
      Matrix.diagonal_sub]
    congr 1
    funext k
    simp only [Pi.star_apply, Function.comp_apply, RCLike.star_def, Pi.sub_apply]
    push_cast
    rw [RCLike.conj_ofReal, sq]
    rfl
  have e : 1 - (U * D * star U)ᴴ * (U * D * star U) = U * (1 - Dᴴ * D) * Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose (U * D * star U), star_mul, star_mul, star_star,
      ← Matrix.star_eq_conjTranspose U]
    calc 1 - U * (star D * star U) * (U * D * star U)
        = 1 - U * star D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * star U - U * (star D * D) * star U := by
          rw [hU1, Matrix.mul_one, hU2]; simp only [Matrix.mul_assoc]
      _ = U * (1 - Dᴴ * D) * star U := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.star_eq_conjTranspose D]
  rw [e, hDD]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro k
  simp only [Pi.zero_apply]
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hf k))

/-- `‖L‖ ≤ 1` gives `L†L ⪯ 1`. -/
lemma one_sub_LL_psd (L : Matrix ι ι ℂ) (hL : opNorm L ≤ 1) : (1 - Lᴴ * L).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  · intro x
    have hn : ∀ y : ι → ℂ, star y ⬝ᵥ y =
        ((‖(WithLp.toLp 2 y : EuclideanSpace ℂ ι)‖ ^ 2 : ℝ) : ℂ) := by
      intro y
      rw [EuclideanSpace.norm_sq_eq]
      push_cast
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, PiLp.toLp_apply]
      apply Finset.sum_congr rfl
      intro i _
      exact Complex.conj_mul' (y i)
    have h1 : star x ⬝ᵥ ((1 - Lᴴ * L) *ᵥ x) = star x ⬝ᵥ x - star (L *ᵥ x) ⬝ᵥ (L *ᵥ x) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_conjTranspose]
    have hLx : ‖(WithLp.toLp 2 (L *ᵥ x) : EuclideanSpace ℂ ι)‖ ≤
        ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ := by
      have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) L).le_opNorm (WithLp.toLp 2 x)
      rw [Matrix.toEuclideanCLM_toLp] at h
      have hL' : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) L‖ ≤ 1 := hL
      calc _ ≤ _ := h
        _ ≤ 1 * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ :=
            mul_le_mul_of_nonneg_right hL' (norm_nonneg _)
        _ = _ := one_mul _
    rw [h1, hn, hn, ← Complex.ofReal_sub]
    apply Complex.zero_le_real.mpr
    have h0 := norm_nonneg (WithLp.toLp 2 (L *ᵥ x) : EuclideanSpace ℂ ι)
    nlinarith

lemma sub_kron (A B : Matrix ι ι ℂ) (E : Matrix (Fin 2) (Fin 2) ℂ) :
    (A - B) ⊗ₖ E = A ⊗ₖ E - B ⊗ₖ E := by
  ext; simp [sub_mul]

end L312Aux

open L312Aux in
/-- **Lemma 3.12** (arXiv:2609.36203v1, p. 16), corrected: `‖L‖ ≤ 1` added. Let
`V = L ⊗ σ† + L† ⊗ σ` on `H_S ⊗ ℂ²`, `n̂ = σ†σ = |1⟩⟨1|` and `t^{n̂} = I ⊗ (|0⟩⟨0| + t|1⟩⟨1|)`. If
`‖L‖ ≤ 1`, `δ ≥ 0` and `t ≥ 1`, then `e^{i√δV} t^{n̂} e^{−i√δV} ⪯ (1 + 2δ(t − 1))(2t − 1)^{n̂}` in the Loewner
order. -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (L : Op ι) (hL : opNorm L ≤ 1)
    (δ t : ℝ) (hδ : 0 ≤ δ) (ht : 1 ≤ t) :
    let V : Op (ι × Fin 2) :=
      L ⊗ₖ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))ᴴ + Lᴴ ⊗ₖ Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)
    let pw (x : ℝ) : Op (ι × Fin 2) := (1 : Op ι) ⊗ₖ Matrix.diagonal ![(1 : ℂ), (x : ℂ)]
    (((1 + 2 * δ * (t - 1) : ℝ) : ℂ) • pw (2 * t - 1) -
        NormedSpace.exp ((Complex.I * (Real.sqrt δ : ℂ)) • V) * pw t *
          NormedSpace.exp ((-Complex.I * (Real.sqrt δ : ℂ)) • V)).PosSemidef := by
  intro V pw
  -- notation
  set E00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1 with hE00
  set E01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1 with hE01
  set E10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1 with hE10
  set E11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1 with hE11
  set P1 : Op (ι × Fin 2) := (1 : Op ι) ⊗ₖ E11 with hP1
  set A00 : Op (ι × Fin 2) := (1 : Op ι) ⊗ₖ E00 with hA00
  set U : Op (ι × Fin 2) := NormedSpace.exp ((-Complex.I * (Real.sqrt δ : ℂ)) • V) with hU
  set R10 : Op ι := Rblk δ L 1 0 with hR10
  set R11 : Op ι := Rblk δ L 1 1 with hR11
  set W1 : Op (ι × Fin 2) := (Real.sqrt δ : ℂ) • (R10 ⊗ₖ E10) with hW1
  set W2 : Op (ι × Fin 2) := R11 ⊗ₖ E11 with hW2
  -- unit computations
  have hσ : (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))ᴴ = E10 := by
    rw [hE10, Matrix.conjTranspose_single, star_one]
  have hE10h : E10ᴴ = E01 := by rw [hE10, hE01, Matrix.conjTranspose_single, star_one]
  have hE11h : E11ᴴ = E11 := by rw [hE11, Matrix.conjTranspose_single, star_one]
  have u1 : E01 * E10 = E00 := by rw [hE01, hE10, hE00, single_mul_single_same, mul_one]
  have u2 : E11 * E11 = E11 := by rw [hE11, single_mul_single_same, mul_one]
  have u3 : E11 * E00 = 0 := by rw [hE11, hE00]; simp
  have u4 : E11 * E01 = 0 := by rw [hE11, hE01]; simp
  have u5 : E11 * E10 = E10 := by rw [hE11, hE10, single_mul_single_same, mul_one]
  have u6 : E10 * E11 = 0 := by rw [hE10, hE11]; simp
  have u7 : E11 * E10 = E10 := u5
  have u8 : E01 * E11 = E01 := by rw [hE01, hE11, single_mul_single_same, mul_one]
  have hE0011 : E00 + E11 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hE00, hE11]
  -- `V` is Hermitian and `U` is unitary
  have hVh : Vᴴ = V := by
    show (L ⊗ₖ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))ᴴ +
      Lᴴ ⊗ₖ Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, add_comm]
  have hU' : NormedSpace.exp ((Complex.I * (Real.sqrt δ : ℂ)) • V) = Uᴴ := by
    rw [hU, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hVh]
    congr 2
    simp [Complex.conj_ofReal]
  have hUU : Uᴴ * U = 1 := by
    rw [← hU', hU, ← Matrix.exp_add_of_commute]
    · rw [← add_smul]
      simp
    · exact ((Commute.refl V).smul_left _).smul_right _
  -- `pw x = 1 + (x - 1) P1`
  have hpw : ∀ x : ℝ, pw x = 1 + ((x : ℂ) - 1) • P1 := by
    intro x
    have hd : Matrix.diagonal ![(1 : ℂ), (x : ℂ)] = 1 + ((x : ℂ) - 1) • E11 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hE11]
    show (1 : Op ι) ⊗ₖ Matrix.diagonal ![(1 : ℂ), (x : ℂ)] = _
    rw [hd, Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.one_kronecker_one]
  -- the block form of `U` (Lemma 3.11)
  have hUform : U = Rblk δ L 0 0 ⊗ₖ E00 + (Real.sqrt δ : ℂ) • (Rblk δ L 0 1 ⊗ₖ E01) +
      ((Real.sqrt δ : ℂ) • (R10 ⊗ₖ E10) + R11 ⊗ₖ E11) := by
    have h311 := LatticeLindbladSim.lemma_3_11 L δ hδ
    have e : U = _ := h311
    rw [e]
    simp [Fin.sum_univ_two, hE00, hE01, hE10, hE11, hR10, hR11]
  -- `P1 U = W1 + W2`
  have hPU : P1 * U = W1 + W2 := by
    rw [hUform, hP1, hW1, hW2]
    simp only [mul_add, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, u3, u4, u5, u2,
      Matrix.kronecker_zero, smul_zero, zero_add]
  -- the atoms
  have hG : Uᴴ * P1 * U = W1ᴴ * W1 + W1ᴴ * W2 + W2ᴴ * W1 + W2ᴴ * W2 := by
    have hP1h : P1ᴴ = P1 := by rw [hP1, Matrix.conjTranspose_kronecker, hE11h,
      Matrix.conjTranspose_one]
    have hP1P1 : P1 * P1 = P1 := by rw [hP1, ← Matrix.mul_kronecker_mul, Matrix.one_mul, u2]
    calc Uᴴ * P1 * U = (P1 * U)ᴴ * (P1 * U) := by
          rw [Matrix.conjTranspose_mul, hP1h, ← Matrix.mul_assoc (Uᴴ * P1) P1 U,
            Matrix.mul_assoc Uᴴ P1 P1, hP1P1]
      _ = _ := by
          rw [hPU, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
          abel
  have hW11 : W1ᴴ * W1 = (δ : ℂ) • ((R10ᴴ * R10) ⊗ₖ E00) := by
    rw [hW1, Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker, hE10h, Matrix.smul_mul,
      Matrix.mul_smul, ← Matrix.mul_kronecker_mul, u1, smul_smul]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hδ]
  have hW22 : W2ᴴ * W2 = (R11ᴴ * R11) ⊗ₖ E11 := by
    rw [hW2, Matrix.conjTranspose_kronecker, hE11h, ← Matrix.mul_kronecker_mul, u2]
  have h1 : (1 : Op (ι × Fin 2)) = A00 + P1 := by
    rw [hA00, hP1, ← Matrix.kronecker_add, hE0011, Matrix.one_kronecker_one]
  -- the operator inequality as an identity
  have key : ((1 + 2 * δ * (t - 1) : ℝ) : ℂ) • pw (2 * t - 1) -
      NormedSpace.exp ((Complex.I * (Real.sqrt δ : ℂ)) • V) * pw t *
        NormedSpace.exp ((-Complex.I * (Real.sqrt δ : ℂ)) • V) =
      ((t - 1 : ℝ) : ℂ) • ((W1 - W2)ᴴ * (W1 - W2) +
        ((2 * δ : ℝ) : ℂ) • ((1 - R10ᴴ * R10) ⊗ₖ E00) + (2 : ℂ) • ((1 - R11ᴴ * R11) ⊗ₖ E11) +
        ((2 * δ + 4 * δ * (t - 1) : ℝ) : ℂ) • P1) := by
    rw [hU', ← hU, hpw, hpw]
    have e1 : Uᴴ * (1 + ((t : ℂ) - 1) • P1) * U = 1 + ((t : ℂ) - 1) • (Uᴴ * P1 * U) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hUU, Matrix.mul_smul, Matrix.smul_mul]
    rw [e1, hG, hW11, hW22, sub_kron, sub_kron, ← hA00, ← hP1]
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hW11, hW22]
    rw [h1]
    push_cast
    module
  -- positivity of the pieces
  have hA : (Lᴴ * L).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self L
  have hD : (L * Lᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self L
  have h11 : (1 - R11ᴴ * R11).PosSemidef := by
    rw [hR11]
    simp only [Rblk, Fin.isValue, one_ne_zero, ↓reduceIte]
    exact one_sub_cfc_psd _ hD _ (fun k => Real.cos_sq_le_one _)
  have h10 : (1 - R10ᴴ * R10).PosSemidef := by
    rw [hR10]
    simp only [Rblk, Fin.isValue, one_ne_zero, ↓reduceIte]
    set S := cfc (fun x : ℝ => Real.sinc (Real.sqrt δ * Real.sqrt x)) (Lᴴ * L) with hS
    have e : 1 - ((-Complex.I) • (L * S))ᴴ * ((-Complex.I) • (L * S)) =
        (1 - Sᴴ * S) + Sᴴ * (1 - Lᴴ * L) * S := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.conjTranspose_mul]
      have hc : star (-Complex.I) * (-Complex.I) = 1 := by simp
      rw [hc, one_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
      abel
    rw [e]
    refine Matrix.PosSemidef.add ?_ ((one_sub_LL_psd L hL).conjTranspose_mul_mul_same S)
    exact one_sub_cfc_psd _ hA _ (fun k => by
      have := Real.abs_sinc_le_one (Real.sqrt δ * Real.sqrt (hA.eigenvalues k))
      nlinarith [abs_nonneg (Real.sinc (Real.sqrt δ * Real.sqrt (hA.eigenvalues k))),
        sq_abs (Real.sinc (Real.sqrt δ * Real.sqrt (hA.eigenvalues k)))])
  have hP1psd : P1.PosSemidef := psd_kron_single 1 Matrix.PosSemidef.one 1
  have hcast : ∀ r : ℝ, 0 ≤ r → (0 : ℂ) ≤ (r : ℂ) := fun r hr => Complex.zero_le_real.mpr hr
  rw [key]
  apply Matrix.PosSemidef.smul _ (hcast _ (by linarith))
  apply Matrix.PosSemidef.add
  apply Matrix.PosSemidef.add
  apply Matrix.PosSemidef.add
  · exact Matrix.posSemidef_conjTranspose_mul_self _
  · exact (psd_kron_single _ h10 0).smul (hcast _ (by positivity))
  · exact (psd_kron_single _ h11 1).smul (by norm_num)
  · exact hP1psd.smul (hcast _ (by nlinarith))
