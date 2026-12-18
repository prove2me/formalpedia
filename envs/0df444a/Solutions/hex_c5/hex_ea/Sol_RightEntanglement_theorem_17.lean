-- Prove2me | solution 1 for RightEntanglement.theorem_17
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:05:37.794676+00:00
-- url     : https://prove2.me/submissions/4ff97b79-932f-4a0e-9b19-c18d9754f923

import Theorems.hex_e8.hex_43.Thm_RightEntanglement_lemma_14
import Definitions.hex_84.hex_ea.Def_RightEntanglement_Flag

open scoped Matrix Kronecker ComplexOrder

namespace RightEntanglement
namespace W56F

lemma sqrt2_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma sqrt2_sq' : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by rw [sq]; exact sqrt2_sq

lemma sqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  have : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact_mod_cast this.ne'

section schmidt

lemma suppProj_of {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (V : Matrix ι (Fin r) ℂ)
    (hV : Vᴴ * V = 1) (μ : Fin r → ℝ) (hμ : ∀ k, μ k ≠ 0) :
    IsSuppProj (V * Matrix.diagonal (fun k => (μ k : ℂ)) * Vᴴ) (V * Vᴴ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
  · intro v hv
    have h1 : (Vᴴ * (V * Matrix.diagonal (fun k => (μ k : ℂ)) * Vᴴ)) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    have e : Vᴴ * (V * Matrix.diagonal (fun k => (μ k : ℂ)) * Vᴴ) =
        Matrix.diagonal (fun k => (μ k : ℂ)) * Vᴴ := by
      simp only [← Matrix.mul_assoc]; rw [hV, Matrix.one_mul]
    rw [e, ← Matrix.mulVec_mulVec] at h1
    have h2 : Vᴴ *ᵥ v = 0 := by
      funext k
      have := congrFun h1 k
      rw [Matrix.mulVec_diagonal] at this
      simp only [Pi.zero_apply, mul_eq_zero] at this ⊢
      rcases this with h | h
      · exact absurd (by exact_mod_cast h) (hμ k)
      · exact h
    rw [← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]

theorem schmidt {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ) (hψ : IsUnitVec ψ) :
    ∃ (r : ℕ) (VA : Matrix (Fin dA) (Fin r) ℂ) (VB : Matrix (Fin dB) (Fin r) ℂ) (σ : Fin r → ℝ),
      VAᴴ * VA = 1 ∧ VBᴴ * VB = 1 ∧ (∀ k, 0 < σ k) ∧
      coeffMat ψ = VA * Matrix.diagonal (fun k => (σ k : ℂ)) * VBᵀ ∧
      ∑ k, σ k ^ 2 = 1 ∧
      IsSuppProj (reducedA ψ) (VA * VAᴴ) ∧ IsSuppProj (reducedB ψ) (VB * VBᴴ) := by
  classical
  set Ψ := coeffMat ψ with hΨ
  have hρ' : reducedA ψ = Ψ * Ψᴴ := rfl
  have hρH : (reducedA ψ).IsHermitian := by
    rw [hρ']; exact Matrix.isHermitian_mul_conjTranspose_self Ψ
  have hρpsd : (reducedA ψ).PosSemidef := by
    rw [hρ']; exact Matrix.posSemidef_self_mul_conjTranspose Ψ
  set ρ := reducedA ψ with hρdef
  set U : Matrix (Fin dA) (Fin dA) ℂ := (hρH.eigenvectorUnitary : Matrix (Fin dA) (Fin dA) ℂ)
    with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam := hρH.eigenvalues with hlam
  have hD : star U * ρ * U = Matrix.diagonal (fun j => (lam j : ℂ)) := by
    have := hρH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    rw [this]; rfl
  have hρU : ρ = U * Matrix.diagonal (fun j => (lam j : ℂ)) * star U := by
    rw [← hD]
    calc ρ = (U * star U) * ρ * (U * star U) := by rw [hUU']; simp
      _ = U * (star U * ρ * U) * star U := by noncomm_ring
  let K := {j : Fin dA // lam j ≠ 0}
  let eK := Fintype.equivFin K
  set r := Fintype.card K with hr
  let VA : Matrix (Fin dA) (Fin r) ℂ := Matrix.of fun i m => U i (eK.symm m).1
  let μ : Fin r → ℝ := fun m => lam (eK.symm m).1
  have hμpos : ∀ m, 0 < μ m := fun m =>
    lt_of_le_of_ne (hρpsd.eigenvalues_nonneg _) (Ne.symm (eK.symm m).2)
  let σ : Fin r → ℝ := fun m => Real.sqrt (μ m)
  have hσpos : ∀ m, 0 < σ m := fun m => Real.sqrt_pos.mpr (hμpos m)
  have hσsq : ∀ m, σ m ^ 2 = μ m := fun m => Real.sq_sqrt (hμpos m).le
  have hVV : VAᴴ * VA = 1 := by
    ext m l
    have := congrFun (congrFun hUU (eK.symm m).1) (eK.symm l).1
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, VA] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]
    by_cases h : m = l
    · subst h; simp
    · have h' : (eK.symm m).1 ≠ (eK.symm l).1 := fun h'' =>
        h (eK.symm.injective (Subtype.ext h''))
      rw [if_neg h, if_neg h']
  have hρV : ρ = VA * Matrix.diagonal (fun m => (μ m : ℂ)) * VAᴴ := by
    ext i i'
    rw [hρU]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, VA, μ]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => lam j ≠ 0)]
    have h0 : ∑ j : {j // ¬ lam j ≠ 0}, U i j.1 * (lam j.1 : ℂ) * star (U i' j.1) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have : lam j.1 = 0 := not_not.mp j.2
      simp [this]
    rw [h0, add_zero]
    rw [← Equiv.sum_comp eK.symm]
  -- support of Ψ
  have hQΨ : VA * VAᴴ * Ψ = Ψ := by
    set Q := 1 - VA * VAᴴ with hQ
    have hQV : Q * VA = 0 := by
      rw [hQ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hVV, Matrix.mul_one, sub_self]
    have hQH : Qᴴ = Q := by
      rw [hQ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    have h1 : (Q * Ψ) * (Q * Ψ)ᴴ = 0 := by
      rw [Matrix.conjTranspose_mul, hQH,
        show Q * Ψ * (Ψᴴ * Q) = Q * (Ψ * Ψᴴ) * Q by simp only [Matrix.mul_assoc]]
      rw [← hρ', hρV, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQV, Matrix.zero_mul,
        Matrix.zero_mul, Matrix.zero_mul]
    have h2 : (Q * Ψ)ᴴ = 0 := by
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [Matrix.conjTranspose_conjTranspose]; exact h1
    have h3 : Q * Ψ = 0 := by
      rw [← Matrix.conjTranspose_conjTranspose (Q * Ψ), h2, Matrix.conjTranspose_zero]
    rw [hQ, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h3
    exact h3.symm
  -- Bob's isometry
  let Dinv : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun m => ((σ m)⁻¹ : ℂ))
  let Dσ : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun m => (σ m : ℂ))
  have hDD : Dσ * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext m
    have : (σ m : ℂ) ≠ 0 := by exact_mod_cast (hσpos m).ne'
    field_simp
  let M : Matrix (Fin r) (Fin dB) ℂ := Dinv * VAᴴ * Ψ
  let VB : Matrix (Fin dB) (Fin r) ℂ := Mᵀ
  have hMM : M * Mᴴ = 1 := by
    have hDinvH : Dinvᴴ = Dinv := by
      rw [Matrix.diagonal_conjTranspose]; congr 1; funext m; simp
    calc M * Mᴴ = Dinv * (VAᴴ * (Ψ * Ψᴴ) * VA) * Dinv := by
          simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDinvH,
            Matrix.mul_assoc]
      _ = Dinv * Matrix.diagonal (fun m => (μ m : ℂ)) * Dinv := by
          rw [← hρ', hρV, show VAᴴ * (VA * Matrix.diagonal (fun m => (μ m : ℂ)) * VAᴴ) * VA =
            Matrix.diagonal (fun m => (μ m : ℂ)) by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc VAᴴ VA, hVV, Matrix.one_mul, Matrix.mul_one]]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; funext m
          have : (σ m : ℂ) ≠ 0 := by exact_mod_cast (hσpos m).ne'
          have h2 : (μ m : ℂ) = (σ m : ℂ) ^ 2 := by rw [← hσsq m]; push_cast; ring
          rw [h2]; field_simp
  have hVBV : VBᴴ * VB = 1 := by
    have : VBᴴ * VB = (M * Mᴴ)ᵀ := by
      have e : (Mᵀ)ᴴ = (Mᴴ)ᵀ := by ext i j; simp
      rw [Matrix.transpose_mul, ← e]
    rw [this, hMM, Matrix.transpose_one]
  have hΨ2 : Ψ = VA * Dσ * VBᵀ := by
    simp only [VB, M, Matrix.transpose_transpose]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc VA Dσ Dinv, hDD,
      Matrix.mul_one, hQΨ]
  have hsum : ∑ k, σ k ^ 2 = 1 := by
    have h := hψ
    unfold IsUnitVec at h
    have htr : ρ.trace = 1 := by
      rw [hρ']
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, hΨ,
        coeffMat, Matrix.of_apply]
      have : ∀ i j, ψ (i, j) * star (ψ (i, j)) = ((‖ψ (i, j)‖ ^ 2 : ℝ) : ℂ) := by
        intro i j
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [this]
      simp_rw [← Complex.ofReal_sum]
      rw [← Fintype.sum_prod_type' (fun i j => ‖ψ (i, j)‖ ^ 2), h, Complex.ofReal_one]
    rw [hρV, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul,
      Matrix.trace_diagonal] at htr
    have : ((∑ k, σ k ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← htr]; push_cast; simp_rw [← hσsq]; push_cast; rfl
    exact_mod_cast this
  refine ⟨r, VA, VB, σ, hVV, hVBV, hσpos, hΨ2, hsum, ?_, ?_⟩
  · rw [hρV]
    exact suppProj_of VA hVV μ fun m => (hμpos m).ne'
  · have hρB : reducedB ψ = VB * Matrix.diagonal (fun m => ((σ m ^ 2 : ℝ) : ℂ)) * VBᴴ := by
      have e1 : (coeffMat ψ)ᵀ = VB * Dσ * VAᵀ := by
        rw [← hΨ, hΨ2, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc]
      have hDσmap : Dσ.map (starRingEnd ℂ) = Dσ := by
        ext a b
        simp only [Dσ, Matrix.map_apply, Matrix.diagonal_apply]
        split_ifs <;> simp
      have hVBmap : (VBᵀ).map (starRingEnd ℂ) = VBᴴ := by
        ext a b; simp [Matrix.conjTranspose_apply]
      have e2 : (coeffMat ψ).map (starRingEnd ℂ) = VA.map (starRingEnd ℂ) * Dσ * VBᴴ := by
        rw [← hΨ, hΨ2, Matrix.map_mul, Matrix.map_mul, hDσmap, hVBmap]
      have e3 : VAᵀ * VA.map (starRingEnd ℂ) = 1 := by
        have := congrArg Matrix.transpose hVV
        rw [Matrix.transpose_mul, Matrix.transpose_one] at this
        rw [← this]; rfl
      unfold reducedB
      rw [e1, e2]
      calc VB * Dσ * VAᵀ * (VA.map (starRingEnd ℂ) * Dσ * VBᴴ)
          = VB * Dσ * (VAᵀ * VA.map (starRingEnd ℂ)) * Dσ * VBᴴ := by
            simp only [Matrix.mul_assoc]
        _ = VB * Matrix.diagonal (fun m => ((σ m ^ 2 : ℝ) : ℂ)) * VBᴴ := by
            rw [e3, Matrix.mul_one, Matrix.mul_assoc VB Dσ Dσ, Matrix.diagonal_mul_diagonal]
            congr 2; funext m; push_cast; ring
    rw [hρB]
    exact suppProj_of VB hVBV (fun m => σ m ^ 2) fun m => (pow_pos (hσpos m) 2).ne'

end schmidt


section perfect

lemma corr_trace {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (ψ : ιA × ιB → ℂ) (E : Matrix ιA ιA ℂ) (F : Matrix ιB ιB ℂ) :
    star ψ ⬝ᵥ ((E ⊗ₖ F) *ᵥ ψ) = (E * coeffMat ψ * Fᵀ * (coeffMat ψ)ᴴ).trace := by
  simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, coeffMat,
    Matrix.of_apply, Fintype.sum_prod_type, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma kron_sum {ι κ α β : Type*} [Fintype α] [Fintype β] (E : α → Matrix ι ι ℂ)
    (F : β → Matrix κ κ ℂ) : (∑ a, E a) ⊗ₖ (∑ b, F b) = ∑ a, ∑ b, E a ⊗ₖ F b := by
  ext p q
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

lemma corr_sum {ιA ιB α β : Type} [Fintype ιA] [Fintype ιB] [Fintype α] [Fintype β]
    (ψ : ιA × ιB → ℂ) (E : α → Matrix ιA ιA ℂ) (F : β → Matrix ιB ιB ℂ) :
    ∑ a, ∑ b, corr ψ (E a) (F b) = corr ψ (∑ a, E a) (∑ b, F b) := by
  unfold corr
  rw [kron_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

lemma corr_nonneg {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (ψ : ιA × ιB → ℂ) {M : Matrix ιA ιA ℂ} {N : Matrix ιB ιB ℂ} (hM : M.PosSemidef)
    (hN : N.PosSemidef) : 0 ≤ corr ψ M N := by
  have := (hM.kronecker hN).dotProduct_mulVec_nonneg ψ
  exact (Complex.nonneg_iff.mp this).1

lemma corr_one {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (ψ : ιA × ιB → ℂ) (hψ : IsUnitVec ψ) : corr ψ 1 1 = 1 := by
  unfold corr
  rw [Matrix.one_kronecker_one, Matrix.one_mulVec]
  unfold IsUnitVec at hψ
  rw [← hψ, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

section zt
open scoped Matrix.Norms.L2Operator MatrixOrder

lemma zero_of_trace {ι : Type*} [Fintype ι] [DecidableEq ι] {E F D : Matrix ι ι ℂ}
    (hE : E.PosSemidef) (hF : F.PosSemidef) (hD : Dᴴ = D) (h : (E * D * F * D).trace.re = 0) :
    E * D * F = 0 := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  obtain ⟨G, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hF.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose] at h ⊢
  set N := B * D * Gᴴ with hN
  have e1 : (Bᴴ * B * D * (Gᴴ * G) * D).trace = (N * Nᴴ).trace := by
    rw [hN, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD]
    rw [show Bᴴ * B * D * (Gᴴ * G) * D = Bᴴ * (B * D * Gᴴ * G * D) by simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hpsd : (N * Nᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose N
  have h0 : (N * Nᴴ).trace = 0 := by
    have hnn := hpsd.trace_nonneg
    apply Complex.ext
    · rw [← e1]; simpa using h
    · exact (Complex.nonneg_iff.mp hnn).2.symm
  have hN0 : N = 0 := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp h0
  calc Bᴴ * B * D * (Gᴴ * G) = Bᴴ * N * G := by rw [hN]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hN0, Matrix.mul_zero, Matrix.zero_mul]

end zt

lemma corr_compress {dA dB r : ℕ} (ψ : Fin dA × Fin dB → ℂ) (VA : Matrix (Fin dA) (Fin r) ℂ)
    (VB : Matrix (Fin dB) (Fin r) ℂ) (D : Matrix (Fin r) (Fin r) ℂ) (hD : Dᴴ = D)
    (hΨ : coeffMat ψ = VA * D * VBᵀ) (E : Matrix (Fin dA) (Fin dA) ℂ)
    (F : Matrix (Fin dB) (Fin dB) ℂ) :
    corr ψ E F = ((VAᴴ * E * VA) * D * (VBᵀ * Fᵀ * (VBᵀ)ᴴ) * D).trace.re := by
  unfold corr
  rw [corr_trace, hΨ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD]
  congr 1
  rw [show E * (VA * D * VBᵀ) * Fᵀ * ((VBᵀ)ᴴ * (D * VAᴴ)) =
      (E * VA * D * VBᵀ * Fᵀ * (VBᵀ)ᴴ * D) * VAᴴ by simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end perfect

section gen
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma mat_eq_zero_of_mulVec {M : Matrix ι ι ℂ} (h : ∀ x, M *ᵥ x = 0) : M = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

lemma le_proj_mul {E P : Matrix ι ι ℂ} (hE : E.PosSemidef) (hPE : (P - E).PosSemidef)
    (hP : IsStarProjection P) : E * (1 - P) = 0 := by
  have hPP : P * P = P := hP.isIdempotentElem
  apply mat_eq_zero_of_mulVec
  intro x
  rw [← Matrix.mulVec_mulVec]
  set y := (1 - P) *ᵥ x with hy
  have hPy : P *ᵥ y = 0 := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self,
      Matrix.zero_mulVec]
  have h1 := hE.dotProduct_mulVec_nonneg y
  have h2 := hPE.dotProduct_mulVec_nonneg y
  rw [Matrix.sub_mulVec, dotProduct_sub, hPy, dotProduct_zero, zero_sub] at h2
  have h3 : star y ⬝ᵥ (E *ᵥ y) = 0 := le_antisymm (neg_nonneg.mp h2) h1
  exact (hE.dotProduct_mulVec_zero_iff y).mp h3

lemma posSemidef_sum' {α : Type*} (s : Finset α) {E : α → Matrix ι ι ℂ}
    (hE : ∀ a, (E a).PosSemidef) : (∑ a ∈ s, E a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hE a).add ih

lemma povm_ortho {α : Type*} [Fintype α] [DecidableEq α] {E : α → Matrix ι ι ℂ}
    (hE : IsPOVM E) (S : Finset α) (hP : IsStarProjection (∑ a ∈ S, E a)) {a b : α}
    (ha : a ∈ S) (hb : b ∉ S) : E a * E b = 0 := by
  set P := ∑ a ∈ S, E a with hPdef
  have h1 : E a * (1 - P) = 0 := by
    refine le_proj_mul (hE.1 a) ?_ hP
    rw [hPdef, ← Finset.add_sum_erase _ _ ha, add_sub_cancel_left]
    exact posSemidef_sum' _ hE.1
  have hQ : 1 - P = ∑ a ∈ Sᶜ, E a := by
    rw [← hE.2, ← Finset.sum_add_sum_compl S E, hPdef, add_sub_cancel_left]
  have hQproj : IsStarProjection (1 - P) := hP.one_sub
  have h2 : E b * (1 - (1 - P)) = 0 := by
    refine le_proj_mul (hE.1 b) ?_ hQproj
    rw [hQ, ← Finset.add_sum_erase _ _ (Finset.mem_compl.mpr hb), add_sub_cancel_left]
    exact posSemidef_sum' _ hE.1
  rw [sub_sub_cancel] at h2
  have h3 : P * E b = 0 := by
    have hPH : Pᴴ = P := (Matrix.star_eq_conjTranspose P).symm.trans hP.isSelfAdjoint.star_eq
    have := congrArg Matrix.conjTranspose h2
    rwa [Matrix.conjTranspose_mul, (hE.1 b).1.eq, hPH, Matrix.conjTranspose_zero] at this
  calc E a * E b = E a * (P + (1 - P)) * E b := by rw [add_sub_cancel, Matrix.mul_one]
    _ = E a * (P * E b) + E a * (1 - P) * E b := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [h3, h1, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- a Hermitian idempotent matrix is `W W†` for an isometry `W` -/
lemma proj_isometry {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hP : P * P = P) :
    ∃ (k : ℕ) (W : Matrix ι (Fin k) ℂ), Wᴴ * W = 1 ∧ W * Wᴴ = P := by
  classical
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam := hH.eigenvalues with hlam
  have hD : star U * P * U = Matrix.diagonal (fun j => (lam j : ℂ)) := by
    have := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    rw [this]; rfl
  have hPU : P = U * Matrix.diagonal (fun j => (lam j : ℂ)) * star U := by
    rw [← hD]
    calc P = (U * star U) * P * (U * star U) := by rw [hUU']; simp
      _ = U * (star U * P * U) * star U := by noncomm_ring
  have hlam1 : ∀ j, (lam j : ℂ) * lam j = lam j := by
    intro j
    have h1 : Matrix.diagonal (fun j => (lam j : ℂ)) * Matrix.diagonal (fun j => (lam j : ℂ)) =
        Matrix.diagonal (fun j => (lam j : ℂ)) := by
      rw [← hD]
      calc star U * P * U * (star U * P * U) = star U * P * (U * star U) * P * U := by
            noncomm_ring
        _ = star U * (P * P) * U := by rw [hUU']; noncomm_ring
        _ = star U * P * U := by rw [hP]
    have := congrFun (congrFun h1 j) j
    simpa [Matrix.diagonal_mul_diagonal] using this
  let K := {j : ι // lam j ≠ 0}
  have hlamK : ∀ k : K, (lam k.1 : ℂ) = 1 := fun k => by
    have h := hlam1 k.1
    have hne : (lam k.1 : ℂ) ≠ 0 := by exact_mod_cast k.2
    exact (mul_left_cancel₀ hne (h.trans (mul_one _).symm))
  let eK := Fintype.equivFin K
  refine ⟨Fintype.card K, Matrix.of fun i m => U i (eK.symm m).1, ?_, ?_⟩
  · ext m l
    have := congrFun (congrFun hUU (eK.symm m).1) (eK.symm l).1
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]
    by_cases h : m = l
    · subst h; simp
    · have h' : (eK.symm m).1 ≠ (eK.symm l).1 := fun h'' =>
        h (eK.symm.injective (Subtype.ext h''))
      rw [if_neg h, if_neg h']
  · ext i i'
    rw [hPU]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => lam j ≠ 0)]
    have h0 : ∑ j : {j // ¬ lam j ≠ 0}, U i j.1 * (lam j.1 : ℂ) * star (U i' j.1) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have : lam j.1 = 0 := not_not.mp j.2
      simp [this]
    rw [h0, add_zero]
    rw [← Equiv.sum_comp eK.symm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hlamK]; ring


end gen

section cancel
variable {k : ℕ} {P : Matrix (Fin k) (Fin k) ℂ}

lemma posdef_left_cancel {ι : Type*} (hP : P.PosDef) {M N : Matrix (Fin k) ι ℂ}
    (h : P * M = P * N) : M = N := by
  have hu : IsUnit P.det := (hP.det_pos).ne'.isUnit
  have := congrArg (fun Z => P⁻¹ * Z) h
  simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hu] using this

lemma posdef_right_cancel {ι : Type*} (hP : P.PosDef) {M N : Matrix ι (Fin k) ℂ}
    (h : M * P = N * P) : M = N := by
  have hu : IsUnit P.det := (hP.det_pos).ne'.isUnit
  have := congrArg (fun Z => Z * P⁻¹) h
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hu] using this

end cancel

lemma signC_sxy_sq (x y : Fin 2) : signC (sxy x y) * signC (sxy x y) = 1 := by
  fin_cases x <;> fin_cases y <;> simp [sxy, signC]

lemma alpha_ne (x y : Fin 2) : signC (sxy x y) / (Real.sqrt 2 : ℂ) ≠ 0 := by
  have := sqrt2_ne
  fin_cases x <;> fin_cases y <;> simp [sxy, signC, this]

lemma tail {α β γ δ : Type*} [Fintype β] [Fintype γ] {P : Matrix α β ℂ} {Q : Matrix β γ ℂ}
    {R : Matrix α γ ℂ} (h : P * Q = R) (Z : Matrix γ δ ℂ) : P * (Q * Z) = R * Z := by
  rw [← Matrix.mul_assoc, h]


lemma s_alpha_c (c : ℝ) (x y : Fin 2) :
    signC (sxy x y) * ((c : ℂ) * signC (sxy x y)) = (c : ℂ) := by
  rw [mul_left_comm, signC_sxy_sq, mul_one]

lemma alpha_ne_c (c : ℝ) (hc : 0 < c) (x y : Fin 2) : (c : ℂ) * signC (sxy x y) ≠ 0 := by
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  fin_cases x <;> fin_cases y <;> simp [sxy, signC, this]

lemma sign_kill {k : ℕ} {P : Matrix (Fin k) (Fin k) ℂ} (hP : P.PosDef)
    (G L : Fin 2 → Matrix (Fin k) (Fin k) ℂ)
    (h : ∀ x y, G x * P = signC (sxy x y) • (P * L y)) : (∀ x, G x = 0) ∧ (∀ y, L y = 0) := by
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  simp only [sxy, signC] at h00 h01 h10 h11
  norm_num at h00 h01 h10 h11
  have hL : L 0 = L 1 := posdef_left_cancel hP (h00.symm.trans h01)
  have hL1 : P * L 1 = 0 := by
    have e0 : P * L 0 = -(P * L 1) := h10.symm.trans h11
    have e : P * L 1 = -(P * L 1) := by rw [← hL] at e0 ⊢; exact e0
    have : (2:ℂ) • (P * L 1) = 0 := by
      rw [two_smul]; nth_rewrite 1 [e]; exact neg_add_cancel _
    have h2 := congrArg (fun Z => (1/2:ℂ) • Z) this
    simpa [smul_smul] using h2
  have hL1' : L 1 = 0 := posdef_left_cancel hP (by rw [hL1, Matrix.mul_zero])
  have hL0 : L 0 = 0 := hL.trans hL1'
  have hLall : ∀ y, L y = 0 := fun y => by fin_cases y; exact hL0; exact hL1'
  refine ⟨fun x => ?_, hLall⟩
  have := h x 0
  rw [hLall, Matrix.mul_zero, smul_zero] at this
  exact posdef_right_cancel hP (by rw [this, Matrix.zero_mul])

lemma bridge_core_c {n m l : ℕ} (c : ℝ) (hc : 0 < c) (D : Matrix (Fin n) (Fin n) ℂ) (hDH : Dᴴ = D)
    (Vf : Matrix (Fin n) (Fin l) ℂ) (Df : Matrix (Fin l) (Fin l) ℂ)
    (DK : Matrix (Fin m) (Fin m) ℂ) (hDf : Df.PosDef) (hDK : DK.PosDef)
    (Jc Jr : Fin 2 → Matrix (Fin n) (Fin m) ℂ)
    (hVV : Vfᴴ * Vf = 1) (hJcJc : ∀ x, (Jc x)ᴴ * Jc x = 1) (hJrJr : ∀ y, (Jr y)ᴴ * Jr y = 1)
    (hJcJr : ∀ x y, (Jc x)ᴴ * Jr y = ((c : ℂ) * signC (sxy x y)) • 1)
    (hVJc : ∀ x, Vfᴴ * Jc x = 0) (hVJr : ∀ y, Vfᴴ * Jr y = 0)
    (hDVf : D * Vf = Vf * Df) (hDJc : ∀ x, D * Jc x = Jc x * DK)
    (hDJr : ∀ y, D * Jr y = Jr y * DK)
    (X Y : Fin 2 → Matrix (Fin n) (Fin n) ℂ) (hXH : ∀ x, (X x)ᴴ = X x)
    (hYH : ∀ y, (Y y)ᴴ = Y y)
    (hXS : ∀ x, (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * X x = X x)
    (hXS' : ∀ x, X x * (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) = X x)
    (hYS : ∀ y, (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) * Y y = Y y)
    (hYS' : ∀ y, Y y * (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) = Y y)
    (h49 : ∀ x y, X x * D * Y y = signC (sxy x y) •
      ((Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * D * (Vf * Vfᴴ + Jr y * (Jr y)ᴴ)))
    (h50 : ∀ x y, X x * D * (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) = signC (sxy x y) •
      ((Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * D * Y y)) :
    ∃ U V : Matrix (Fin m) (Fin l) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      Uᴴ * DK * V = (1 / (c : ℂ)) • Df ∧ U * Df * Vᴴ = (c : ℂ) • DK ∧
      (∀ x, X x = Jc x * U * Vfᴴ + Vf * Uᴴ * (Jc x)ᴴ) ∧
      (∀ y, Y y = Jr y * V * Vfᴴ + Vf * Vᴴ * (Jr y)ᴴ) := by
  have hDfH : Dfᴴ = Df := hDf.1.eq
  have hDKH : DKᴴ = DK := hDK.1.eq
  -- adjoint relations
  have hVfD : Vfᴴ * D = Df * Vfᴴ := by
    have := congrArg Matrix.conjTranspose hDVf
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hDH, hDfH] at this
  have hJcD : ∀ x, (Jc x)ᴴ * D = DK * (Jc x)ᴴ := fun x => by
    have := congrArg Matrix.conjTranspose (hDJc x)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hDH, hDKH] at this
  have hJcV : ∀ x, (Jc x)ᴴ * Vf = 0 := fun x => by
    have := congrArg Matrix.conjTranspose (hVJc x)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] at this
  have hJrV : ∀ y, (Jr y)ᴴ * Vf = 0 := fun y => by
    have := congrArg Matrix.conjTranspose (hVJr y)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] at this
  -- action of the supports
  have SVf : ∀ x, (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * Vf = Vf := fun x => by
    rw [Matrix.add_mul, Matrix.mul_assoc, hVV, Matrix.mul_one, Matrix.mul_assoc, hJcV,
      Matrix.mul_zero, add_zero]
  have S'Vf : ∀ y, (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) * Vf = Vf := fun y => by
    rw [Matrix.add_mul, Matrix.mul_assoc, hVV, Matrix.mul_one, Matrix.mul_assoc, hJrV,
      Matrix.mul_zero, add_zero]
  have SJr : ∀ x y, (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * Jr y =
      ((c : ℂ) * signC (sxy x y)) • Jc x := fun x y => by
    rw [Matrix.add_mul, Matrix.mul_assoc, hVJr, Matrix.mul_zero, zero_add, Matrix.mul_assoc,
      hJcJr, Matrix.mul_smul, Matrix.mul_one]
  have S'Jr : ∀ y, (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) * Jr y = Jr y := fun y => by
    rw [Matrix.add_mul, Matrix.mul_assoc, hVJr, Matrix.mul_zero, zero_add, Matrix.mul_assoc,
      hJrJr, Matrix.mul_one]
  have SJc : ∀ x, (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * Jc x = Jc x := fun x => by
    rw [Matrix.add_mul, Matrix.mul_assoc, hVJc, Matrix.mul_zero, zero_add, Matrix.mul_assoc,
      hJcJc, Matrix.mul_one]
  have VfS : ∀ x, Vfᴴ * (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) = Vfᴴ := fun x => by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hVV, Matrix.one_mul, ← Matrix.mul_assoc, hVJc,
      Matrix.zero_mul, add_zero]
  have JcS : ∀ x, (Jc x)ᴴ * (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) = (Jc x)ᴴ := fun x => by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hJcV, Matrix.zero_mul, zero_add,
      ← Matrix.mul_assoc, hJcJc, Matrix.one_mul]
  have JcS' : ∀ x y, (Jc x)ᴴ * (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) =
      ((c : ℂ) * signC (sxy x y)) • (Jr y)ᴴ := fun x y => by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hJcV, Matrix.zero_mul, zero_add,
      ← Matrix.mul_assoc, hJcJr, Matrix.smul_mul, Matrix.one_mul]
  have XJr : ∀ x y, X x * Jr y = ((c : ℂ) * signC (sxy x y)) • (X x * Jc x) := fun x y => by
    conv_lhs => rw [← hXS' x]
    rw [Matrix.mul_assoc, SJr, Matrix.mul_smul]
  have JcY : ∀ x y, (Jc x)ᴴ * Y y = ((c : ℂ) * signC (sxy x y)) • ((Jr y)ᴴ * Y y) := fun x y => by
    conv_lhs => rw [← hYS y]
    rw [← Matrix.mul_assoc, JcS', Matrix.smul_mul]
  -- the four sandwiches of (50)
  have r52a : ∀ x y, Vfᴴ * (X x * (Vf * Df)) = signC (sxy x y) • (Df * (Vfᴴ * (Y y * Vf))) := by
    intro x y
    have e := congrArg (fun Z => Vfᴴ * Z * Vf) (h50 x y)
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul] at e
    rw [S'Vf, hDVf, ← Matrix.mul_assoc Vfᴴ (Vf * Vfᴴ + Jc x * (Jc x)ᴴ), VfS,
      ← Matrix.mul_assoc Vfᴴ D, hVfD] at e
    rw [e]; simp only [Matrix.mul_assoc]
  have r52b : ∀ x y, (Jc x)ᴴ * (X x * (Jr y * DK)) = signC (sxy x y) • (DK * ((Jc x)ᴴ * (Y y * Jr y))) := by
    intro x y
    have e := congrArg (fun Z => (Jc x)ᴴ * Z * Jr y) (h50 x y)
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul] at e
    rw [S'Jr, hDJr, ← Matrix.mul_assoc (Jc x)ᴴ (Vf * Vfᴴ + Jc x * (Jc x)ᴴ), JcS,
      ← Matrix.mul_assoc (Jc x)ᴴ D, hJcD] at e
    rw [e]; simp only [Matrix.mul_assoc]
  have r53a : ∀ x y, (Jc x)ᴴ * (X x * (Vf * Df)) = signC (sxy x y) • (DK * ((Jc x)ᴴ * (Y y * Vf))) := by
    intro x y
    have e := congrArg (fun Z => (Jc x)ᴴ * Z * Vf) (h50 x y)
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul] at e
    rw [S'Vf, hDVf, ← Matrix.mul_assoc (Jc x)ᴴ (Vf * Vfᴴ + Jc x * (Jc x)ᴴ), JcS,
      ← Matrix.mul_assoc (Jc x)ᴴ D, hJcD] at e
    rw [e]; simp only [Matrix.mul_assoc]
  have r53b : ∀ x y, Vfᴴ * (X x * (Jr y * DK)) = signC (sxy x y) • (Df * (Vfᴴ * (Y y * Jr y))) := by
    intro x y
    have e := congrArg (fun Z => Vfᴴ * Z * Jr y) (h50 x y)
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul] at e
    rw [S'Jr, hDJr, ← Matrix.mul_assoc Vfᴴ (Vf * Vfᴴ + Jc x * (Jc x)ᴴ), VfS,
      ← Matrix.mul_assoc Vfᴴ D, hVfD] at e
    rw [e]; simp only [Matrix.mul_assoc]
  -- (52a): the flag blocks vanish
  obtain ⟨hΓ, hΛ⟩ := sign_kill hDf (fun x => Vfᴴ * (X x * Vf)) (fun y => Vfᴴ * (Y y * Vf))
    (fun x y => by simp only [Matrix.mul_assoc]; exact r52a x y)
  -- (52b): the Magic-Square blocks vanish
  have r52b' : ∀ x y, (Jc x)ᴴ * (X x * Jc x) * DK =
      signC (sxy x y) • (DK * ((Jr y)ᴴ * (Y y * Jr y))) := by
    intro x y
    have e := r52b x y
    rw [← Matrix.mul_assoc (X x) (Jr y) DK, XJr, ← Matrix.mul_assoc (Jc x)ᴴ (Y y) (Jr y),
      JcY] at e
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc] at e
    refine smul_right_injective _ ((alpha_ne_c c hc x y)) ?_
    simp only [smul_smul, Matrix.mul_assoc]
    convert e using 2 <;> ring
  obtain ⟨hΔ, hΘ⟩ := sign_kill hDK (fun x => (Jc x)ᴴ * (X x * Jc x))
    (fun y => (Jr y)ᴴ * (Y y * Jr y)) r52b'
  -- (53)
  have r53a' : ∀ x y, (Jc x)ᴴ * (X x * Vf) * Df =
      (c : ℂ) • (DK * ((Jr y)ᴴ * (Y y * Vf))) := by
    intro x y
    have e := r53a x y
    rw [← Matrix.mul_assoc (Jc x)ᴴ (Y y) Vf, JcY] at e
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, (s_alpha_c c)] at e
    simp only [Matrix.mul_assoc]; exact e
  have hUx : ∀ x, (Jc x)ᴴ * (X x * Vf) = (Jc 0)ᴴ * (X 0 * Vf) := fun x =>
    posdef_right_cancel hDf ((r53a' x 0).trans (r53a' 0 0).symm)
  have hs2 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hVy : ∀ y, (Jr y)ᴴ * (Y y * Vf) = (Jr 0)ᴴ * (Y 0 * Vf) := fun y =>
    posdef_left_cancel hDK (smul_right_injective _ hs2 ((r53a' 0 y).symm.trans (r53a' 0 0)))
  set U := (Jc 0)ᴴ * (X 0 * Vf) with hU
  set V := (Jr 0)ᴴ * (Y 0 * Vf) with hV
  -- columns of the bridge observables
  have XVf : ∀ x, X x * Vf = Jc x * U := fun x => by
    calc X x * Vf = (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * X x * Vf := by rw [hXS x]
      _ = Vf * (Vfᴴ * (X x * Vf)) + Jc x * ((Jc x)ᴴ * (X x * Vf)) := by
          rw [Matrix.add_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = Jc x * U := by rw [hΓ x, Matrix.mul_zero, zero_add, hUx x]
  have YVf : ∀ y, Y y * Vf = Jr y * V := fun y => by
    calc Y y * Vf = (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) * Y y * Vf := by rw [hYS y]
      _ = Vf * (Vfᴴ * (Y y * Vf)) + Jr y * ((Jr y)ᴴ * (Y y * Vf)) := by
          rw [Matrix.add_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = Jr y * V := by rw [hΛ y, Matrix.mul_zero, zero_add, hVy y]
  have VXJc : ∀ x, Vfᴴ * (X x * Jc x) = Uᴴ := fun x => by
    rw [← hUx x, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hXH,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have VYJr : ∀ y, Vfᴴ * (Y y * Jr y) = Vᴴ := fun y => by
    rw [← hVy y, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hYH,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have XJc : ∀ x, X x * Jc x = Vf * Uᴴ := fun x => by
    calc X x * Jc x = (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * X x * Jc x := by rw [hXS x]
      _ = Vf * (Vfᴴ * (X x * Jc x)) + Jc x * ((Jc x)ᴴ * (X x * Jc x)) := by
          rw [Matrix.add_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = Vf * Uᴴ := by rw [hΔ x, Matrix.mul_zero, add_zero, VXJc x]
  have YJr : ∀ y, Y y * Jr y = Vf * Vᴴ := fun y => by
    calc Y y * Jr y = (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) * Y y * Jr y := by rw [hYS y]
      _ = Vf * (Vfᴴ * (Y y * Jr y)) + Jr y * ((Jr y)ᴴ * (Y y * Jr y)) := by
          rw [Matrix.add_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = Vf * Vᴴ := by rw [hΘ y, Matrix.mul_zero, add_zero, VYJr y]
  -- (49), diagonal blocks
  have e49a : ((c : ℂ) * signC (sxy 0 0)) • (Uᴴ * (DK * V)) = signC (sxy 0 0) • Df := by
    have e := congrArg (fun Z => Vfᴴ * Z * Vf) (h49 0 0)
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, smul_smul, YVf,
      tail (hDJr 0), tail (XJr 0 0), tail (XJc 0), tail hVV, Matrix.one_mul, S'Vf, hDVf,
      tail (SVf 0)] at e
    exact e
  have e49b : U * (Df * Vᴴ) = (c : ℂ) • DK := by
    have e := congrArg (fun Z => (Jc 0)ᴴ * Z * Jr 0) (h49 0 0)
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, smul_smul, YJr,
      tail hDVf, tail (XVf 0), tail (hJcJc 0), Matrix.one_mul, S'Jr, hDJr,
      tail (SJr 0 0), (s_alpha_c c)] at e
    exact e
  have e53b : ((c : ℂ) * signC (sxy 0 0)) • (Uᴴ * DK) =
      signC (sxy 0 0) • (Df * Vᴴ) := by
    have e := r53b 0 0
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      tail (XJr 0 0), tail (XJc 0), tail hVV, Matrix.one_mul, YJr] at e
    exact e
  have e53a : U * Df = (c : ℂ) • (DK * V) := by
    have e := r53a' 0 0
    rw [← hU, ← hV] at e
    exact e
  clear_value U V
  have hs00 : signC (sxy 0 0) = 1 := by simp [sxy, signC]
  have hcne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hc1 : (c : ℂ) * (1 / (c : ℂ)) = 1 := by field_simp
  have hc1' : (1 / (c : ℂ)) * (c : ℂ) = 1 := by field_simp
  have hstarc : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal _
  have hstarc' : star (1 / (c : ℂ)) = 1 / (c : ℂ) := by rw [star_div₀, star_one, hstarc]
  rw [hs00, mul_one] at e49a e53b
  have f49a : Uᴴ * (DK * V) = (1 / (c : ℂ)) • Df := by
    have := congrArg (fun Z => (1 / (c : ℂ)) • Z) e49a
    simp only [smul_smul, one_smul] at this
    rw [hc1', one_smul] at this
    exact this
  have f53b : Uᴴ * DK = (1 / (c : ℂ)) • (Df * Vᴴ) := by
    have := congrArg (fun Z => (1 / (c : ℂ)) • Z) e53b
    simp only [smul_smul, one_smul] at this
    rw [hc1', one_smul] at this
    exact this
  have hUU : Uᴴ * U = 1 := by
    refine posdef_right_cancel hDf ?_
    rw [Matrix.mul_assoc, e53a, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ DK V,
      f49a, smul_smul, hc1, one_smul, Matrix.one_mul]
  have hUU' : U * Uᴴ = 1 := by
    refine posdef_right_cancel hDK ?_
    rw [Matrix.mul_assoc, f53b, Matrix.mul_smul, e49b, smul_smul, hc1', one_smul,
      Matrix.one_mul]
  have g53b : DK * U = (1 / (c : ℂ)) • (V * Df) := by
    have := congrArg Matrix.conjTranspose f53b
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, hDKH, hDfH, hstarc'] at this
    exact this
  have g49a : Vᴴ * (DK * U) = (1 / (c : ℂ)) • Df := by
    have := congrArg Matrix.conjTranspose f49a
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, hDKH, hDfH, hstarc', Matrix.mul_assoc] at this
    exact this
  have g53a : Df * Uᴴ = (c : ℂ) • (Vᴴ * DK) := by
    have := congrArg Matrix.conjTranspose e53a
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, hDKH, hDfH, hstarc] at this
    exact this
  have g49b : V * (Df * Uᴴ) = (c : ℂ) • DK := by
    have := congrArg Matrix.conjTranspose e49b
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, hDKH, hDfH, hstarc, Matrix.mul_assoc] at this
    exact this
  have hVV1 : Vᴴ * V = 1 := by
    refine posdef_right_cancel hDf ?_
    have hVDf : V * Df = (c : ℂ) • (DK * U) := by
      rw [g53b, smul_smul, hc1, one_smul]
    rw [Matrix.mul_assoc, hVDf, Matrix.mul_smul, g49a, smul_smul, hc1, one_smul,
      Matrix.one_mul]
  have hVV2 : V * Vᴴ = 1 := by
    refine posdef_right_cancel hDK ?_
    have hVDK : Vᴴ * DK = (1 / (c : ℂ)) • (Df * Uᴴ) := by
      rw [g53a, smul_smul, hc1', one_smul]
    rw [Matrix.mul_assoc, hVDK, Matrix.mul_smul, g49b, smul_smul, hc1', one_smul,
      Matrix.one_mul]
  refine ⟨U, V, hUU, hUU', hVV1, hVV2, by rw [Matrix.mul_assoc]; exact f49a,
    by rw [Matrix.mul_assoc]; exact e49b, fun x => ?_, fun y => ?_⟩
  · calc X x = X x * (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) := (hXS' x).symm
      _ = X x * Vf * Vfᴴ + X x * Jc x * (Jc x)ᴴ := by
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [XVf, XJc]
  · calc Y y = Y y * (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) := (hYS' y).symm
      _ = Y y * Vf * Vfᴴ + Y y * Jr y * (Jr y)ᴴ := by
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [YVf, YJr]



section kvec
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `|v⟩ ⊗ I_m` -/
def kvec {m : ℕ} (v : κ → ℂ) : Matrix (κ × Fin m) (Fin m) ℂ :=
  Matrix.of fun p j => v p.1 * (if p.2 = j then 1 else 0)

lemma star_ite01 (c : Prop) [Decidable c] :
    star (if c then (1:ℂ) else 0) = if c then 1 else 0 := by
  split_ifs <;> simp

lemma kvec_ct_kvec {m : ℕ} (v w : κ → ℂ) :
    (kvec (m := m) v)ᴴ * kvec (m := m) w = (star v ⬝ᵥ w) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  ext j j'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kvec, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_ite01,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, dotProduct, Pi.star_apply]
  by_cases h : j = j'
  · subst h
    simp only [if_true, mul_one]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [mul_ite, ite_mul, Finset.sum_ite_eq']
  · simp only [if_neg h, mul_zero]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : i = j
    · subst h1; simp [h]
    · simp [h1]

lemma kvec_mul_ct {m : ℕ} (v : κ → ℂ) :
    kvec (m := m) v * (kvec (m := m) v)ᴴ = ketBra v ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) := by
  ext ⟨z, i⟩ ⟨z', i'⟩
  rw [Matrix.mul_apply]
  simp only [kvec, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_ite01,
    Matrix.kroneckerMap_apply, ketBra, Matrix.vecMulVec_apply, Matrix.one_apply, Pi.star_apply]
  by_cases h : i = i'
  · subst h
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  · simp only [if_neg h, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : i = j
    · subst h1; simp [Ne.symm h]
    · simp [h1]

lemma kron1_kvec {m : ℕ} (DK : Matrix (Fin m) (Fin m) ℂ) (v : κ → ℂ) :
    ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * kvec (m := m) v = kvec (m := m) v * DK := by
  ext ⟨z, i⟩ j
  simp only [kvec, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single z (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [Finset.sum_ite_eq', mul_comm]

end kvec

section blocks
variable {κ : Type} [Fintype κ] [DecidableEq κ] {l : ℕ}

def stk {ν : Type*} (A : Matrix (Fin l) ν ℂ) (B : Matrix (κ × Fin l) ν ℂ) :
    Matrix (Option κ × Fin l) ν ℂ :=
  Matrix.of fun p i => Option.elim p.1 (A p.2 i) (fun z => B (z, p.2) i)

def blk (a : Matrix (Fin l) (Fin l) ℂ) (b : Matrix (Fin l) (κ × Fin l) ℂ)
    (c : Matrix (κ × Fin l) (Fin l) ℂ) (d : Matrix (κ × Fin l) (κ × Fin l) ℂ) :
    Matrix (Option κ × Fin l) (Option κ × Fin l) ℂ :=
  Matrix.of fun p q => Option.elim p.1 (Option.elim q.1 (a p.2 q.2) (fun z' => b p.2 (z', q.2)))
    (fun z => Option.elim q.1 (c (z, p.2) q.2) (fun z' => d (z, p.2) (z', q.2)))

lemma stk_mul {ν μ : Type*} [Fintype ν] (A : Matrix (Fin l) ν ℂ) (B : Matrix (κ × Fin l) ν ℂ)
    (M : Matrix ν μ ℂ) : stk A B * M = stk (A * M) (B * M) := by
  ext ⟨h, j⟩ i
  cases h <;> simp [stk, Matrix.mul_apply]

lemma stk_mul_ct {ν : Type*} [Fintype ν] (A A' : Matrix (Fin l) ν ℂ)
    (B B' : Matrix (κ × Fin l) ν ℂ) :
    stk A B * (stk A' B')ᴴ = blk (A * A'ᴴ) (A * B'ᴴ) (B * A'ᴴ) (B * B'ᴴ) := by
  ext ⟨h, j⟩ ⟨h', j'⟩
  cases h <;> cases h' <;> simp [stk, blk, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma blk_add (a b c d a' b' c' d') :
    blk (κ := κ) (l := l) a b c d + blk a' b' c' d' =
      blk (a + a') (b + b') (c + c') (d + d') := by
  ext ⟨h, j⟩ ⟨h', j'⟩
  cases h <;> cases h' <;> simp [blk]

lemma stk_ct_mul {ν : Type*} (A A' : Matrix (Fin l) ν ℂ) (B B' : Matrix (κ × Fin l) ν ℂ) :
    (stk A B)ᴴ * stk A' B' = Aᴴ * A' + Bᴴ * B' := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, stk,
    Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_option, Option.elim]

lemma kron_blk1 :
    (1 : Matrix (Option κ × Fin l) (Option κ × Fin l) ℂ) =
      blk 1 0 0 ((1 : Matrix κ κ ℂ) ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ)) := by
  ext ⟨h, j⟩ ⟨h', j'⟩
  cases h <;> cases h' <;> simp [blk, Matrix.one_apply, Matrix.kroneckerMap_apply]
  split_ifs <;> simp_all

end blocks

section meas
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n m l : ℕ} {Wm : Matrix (κ × Fin m) (Fin n) ℂ} {Vf : Matrix (Fin n) (Fin l) ℂ}
  {U : Matrix (Fin m) (Fin l) ℂ}
  (hWW : Wm * Wmᴴ = 1) (hVV : Vfᴴ * Vf = 1) (hWVf : Wm * Vf = 0) (hUU : Uᴴ * U = 1)
include hWW hVV hWVf hUU

lemma W_Vf : stk Vfᴴ (((1 : Matrix κ κ ℂ) ⊗ₖ Uᴴ) * Wm) * Vf =
    stk (1 : Matrix (Fin l) (Fin l) ℂ) 0 := by
  rw [stk_mul, hVV, Matrix.mul_assoc, hWVf, Matrix.mul_zero]

lemma W_Wm : stk Vfᴴ (((1 : Matrix κ κ ℂ) ⊗ₖ Uᴴ) * Wm) * Wmᴴ =
    stk 0 ((1 : Matrix κ κ ℂ) ⊗ₖ Uᴴ) := by
  have h : Vfᴴ * Wmᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hWVf
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at this
  rw [stk_mul, h, Matrix.mul_assoc, hWW, Matrix.mul_one]

end meas

section fh
lemma stk_unitary {κ : Type} [Fintype κ] [DecidableEq κ] {n m l : ℕ} {Wm : Matrix (κ × Fin m) (Fin n) ℂ}
    {Vf : Matrix (Fin n) (Fin l) ℂ} {U : Matrix (Fin m) (Fin l) ℂ}
    (hWW : Wm * Wmᴴ = 1) (hVV : Vfᴴ * Vf = 1) (hWVf : Wm * Vf = 0) (hUU : Uᴴ * U = 1)
    (hUU' : U * Uᴴ = 1) (hcomp : Vf * Vfᴴ + Wmᴴ * Wm = 1) :
    stk Vfᴴ (((1 : Matrix κ κ ℂ) ⊗ₖ Uᴴ) * Wm) *
      (stk Vfᴴ (((1 : Matrix κ κ ℂ) ⊗ₖ Uᴴ) * Wm))ᴴ = 1 ∧
    (stk Vfᴴ (((1 : Matrix κ κ ℂ) ⊗ₖ Uᴴ) * Wm))ᴴ *
      stk Vfᴴ (((1 : Matrix κ κ ℂ) ⊗ₖ Uᴴ) * Wm) = 1 := by
  have hVW : Vfᴴ * Wmᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hWVf
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at this
  constructor
  · rw [stk_mul_ct, kron_blk1]
    have e1 : Vfᴴ * ((((1 : Matrix κ κ ℂ) ⊗ₖ Uᴴ) * Wm))ᴴ = 0 := by
      rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hVW, Matrix.zero_mul]
    have e2 : (((1 : Matrix κ κ ℂ) ⊗ₖ Uᴴ) * Wm) * Vfᴴᴴ = 0 := by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hWVf, Matrix.mul_zero]
    have e3 : (((1 : Matrix κ κ ℂ) ⊗ₖ Uᴴ) * Wm) * (((1 : Matrix κ κ ℂ) ⊗ₖ Uᴴ) * Wm)ᴴ =
        (1 : Matrix κ κ ℂ) ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ) := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wm, hWW,
        Matrix.one_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUU]
    rw [e1, e2, e3, Matrix.conjTranspose_conjTranspose, hVV]
  · rw [stk_ct_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix κ κ ℂ) ⊗ₖ U),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUU', Matrix.one_kronecker_one, Matrix.one_mul,
      hcomp]

lemma kron_mulVec {ιA ιB : Type} {κA κB : Type*} [Fintype ιA] [Fintype ιB]
    (A : Matrix κA ιA ℂ) (B : Matrix κB ιB ℂ) (ψ : ιA × ιB → ℂ) (p : κA) (q : κB) :
    ((A ⊗ₖ B) *ᵥ ψ) (p, q) = (A * coeffMat ψ * Bᵀ) p q := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.mul_apply,
    coeffMat, Matrix.of_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma trace_normSq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    ∑ p : Fin k × Fin k, ‖A p.1 p.2‖ ^ 2 = (A * Aᴴ).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

end fh

section statelem
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n m l : ℕ} {Wm : Matrix (κ × Fin m) (Fin n) ℂ} {Vf : Matrix (Fin n) (Fin l) ℂ}
  {U V : Matrix (Fin m) (Fin l) ℂ} {DK : Matrix (Fin m) (Fin m) ℂ} {Df : Matrix (Fin l) (Fin l) ℂ}

lemma state_blk (hWW : Wm * Wmᴴ = 1) (hVV : Vfᴴ * Vf = 1) (hWVf : Wm * Vf = 0)
    (hUU : Uᴴ * U = 1) (hVV1 : Vᴴ * V = 1) :
    stk Vfᴴ (((1 : Matrix κ κ ℂ) ⊗ₖ Uᴴ) * Wm) *
      (Vf * Df * Vfᴴ + Wmᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * Wm) *
      (stk Vfᴴ (((1 : Matrix κ κ ℂ) ⊗ₖ Vᴴ) * Wm))ᴴ =
    blk Df 0 0 ((1 : Matrix κ κ ℂ) ⊗ₖ (Uᴴ * DK * V)) := by
  set W := stk Vfᴴ (((1 : Matrix κ κ ℂ) ⊗ₖ Uᴴ) * Wm)
  set W' := stk Vfᴴ (((1 : Matrix κ κ ℂ) ⊗ₖ Vᴴ) * Wm)
  have a1 : W * Vf = stk 1 0 := W_Vf hWW hVV hWVf hUU
  have a2 : W * Wmᴴ = stk 0 ((1 : Matrix κ κ ℂ) ⊗ₖ Uᴴ) := W_Wm hWW hVV hWVf hUU
  have b1 : W' * Vf = stk 1 0 := W_Vf hWW hVV hWVf hVV1
  have b2 : W' * Wmᴴ = stk 0 ((1 : Matrix κ κ ℂ) ⊗ₖ Vᴴ) := W_Wm hWW hVV hWVf hVV1
  have e1 : W * (Vf * Df * Vfᴴ) * W'ᴴ = (W * Vf) * Df * (W' * Vf)ᴴ := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have e2 : W * (Wmᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * Wm) * W'ᴴ =
      (W * Wmᴴ) * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * (W' * Wmᴴ)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.add_mul, e1, e2, a1, a2, b1, b2, stk_mul 1 0 Df, stk_mul_ct,
    stk_mul 0 _ ((1 : Matrix κ κ ℂ) ⊗ₖ DK), stk_mul_ct, blk_add]
  have hk : ((1 : Matrix κ κ ℂ) ⊗ₖ Uᴴ) * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) *
      ((1 : Matrix κ κ ℂ) ⊗ₖ Vᴴ)ᴴ = (1 : Matrix κ κ ℂ) ⊗ₖ (Uᴴ * DK * V) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  rw [hk]
  simp

lemma trace_Dc (c : ℝ) (hc : 0 < c) (hWW : Wm * Wmᴴ = 1) (hVV : Vfᴴ * Vf = 1) (hWVf : Wm * Vf = 0)
    (hUU : Uᴴ * U = 1) (hVV1 : Vᴴ * V = 1) (hDfH : Dfᴴ = Df) (hDKH : DKᴴ = DK)
    (hUDfV : U * Df * Vᴴ = (c : ℂ) • DK) :
    ((Vf * Df * Vfᴴ + Wmᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * Wm) *
      (Vf * Df * Vfᴴ + Wmᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * Wm)).trace =
    (1 + (Fintype.card κ : ℂ) / ((c : ℂ) * (c : ℂ))) * (Df * Df).trace := by
  have hVW : Vfᴴ * Wmᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hWVf
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at this
  have hcne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hDK : DK = (1 / (c : ℂ)) • (U * Df * Vᴴ) := by
    rw [hUDfV, smul_smul, one_div_mul_cancel hcne, one_smul]
  have hDK2 : (DK * DK).trace = (1 / ((c : ℂ) * (c : ℂ))) * (Df * Df).trace := by
    have e : DK * DK = DK * DKᴴ := by rw [hDKH]
    have hs2 : star (1 / (c : ℂ)) = 1 / (c : ℂ) := by
      have : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal _
      rw [star_div₀, star_one, this]
    rw [e, hDK, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hs2, Matrix.trace_smul, smul_eq_mul, one_div_mul_one_div]
    congr 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hDfH]
    rw [show U * Df * Vᴴ * (V * (Df * Uᴴ)) = U * Df * (Vᴴ * V) * Df * Uᴴ by
      simp only [Matrix.mul_assoc], hVV1, Matrix.mul_one,
      Matrix.trace_mul_comm (U * Df * Df) Uᴴ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU,
      Matrix.one_mul]
  have expand : (Vf * Df * Vfᴴ + Wmᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * Wm) *
      (Vf * Df * Vfᴴ + Wmᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * Wm) =
      Vf * (Df * Df) * Vfᴴ + Wmᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ (DK * DK)) * Wm := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    have t1 : Vf * Df * Vfᴴ * (Vf * Df * Vfᴴ) = Vf * (Df * Df) * Vfᴴ := by
      rw [show Vf * Df * Vfᴴ * (Vf * Df * Vfᴴ) = Vf * Df * (Vfᴴ * Vf) * Df * Vfᴴ by
        simp only [Matrix.mul_assoc], hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have t2 : Vf * Df * Vfᴴ * (Wmᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * Wm) = 0 := by
      rw [show Vf * Df * Vfᴴ * (Wmᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * Wm) =
        Vf * Df * (Vfᴴ * Wmᴴ) * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * Wm by
          simp only [Matrix.mul_assoc], hVW]; simp
    have t3 : Wmᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * Wm * (Vf * Df * Vfᴴ) = 0 := by
      rw [show Wmᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * Wm * (Vf * Df * Vfᴴ) =
        Wmᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * (Wm * Vf) * Df * Vfᴴ by
          simp only [Matrix.mul_assoc], hWVf]; simp
    have t4 : Wmᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * Wm * (Wmᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * Wm) =
        Wmᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ (DK * DK)) * Wm := by
      rw [show Wmᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * Wm * (Wmᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * Wm) =
        Wmᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * (Wm * Wmᴴ) * ((1 : Matrix κ κ ℂ) ⊗ₖ DK) * Wm by
          simp only [Matrix.mul_assoc], hWW, Matrix.mul_one, Matrix.mul_assoc Wmᴴ,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [t1, t2, t3, t4, add_zero, zero_add]
  rw [expand, Matrix.trace_add, Matrix.trace_mul_comm (Vf * (Df * Df)) Vfᴴ, ← Matrix.mul_assoc,
    hVV, Matrix.one_mul,
    Matrix.trace_mul_comm (Wmᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ (DK * DK))) Wm, ← Matrix.mul_assoc,
    hWW, Matrix.one_mul, Matrix.trace_kronecker, hDK2, Matrix.trace_one]
  ring

end statelem

lemma map_conj_ct {κ ι : Type*} (M : Matrix κ ι ℂ) :
    (M.map (starRingEnd ℂ))ᴴ = (Mᴴ).map (starRingEnd ℂ) := by
  ext i j; simp [Matrix.conjTranspose_apply]

lemma map_conj_tr {κ ι : Type*} (M : Matrix κ ι ℂ) :
    (M.map (starRingEnd ℂ))ᵀ = Mᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply]



section flagV
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  (G : Game X Y A B) (FD : FlagData X Y A B) (π' : X ⊕ Fin 2 → Y ⊕ Fin 2 → ℝ)

lemma V_flag_l (x : X) (y : Y) (b : Option B ⊕ (ℤˣ ⊕ A)) (hb : b ≠ .inl none) :
    (flagGame G FD π').V (.inl x) (.inl y) (.inl none) b = false := by
  rcases b with (_ | b) | e
  · exact absurd rfl hb
  · simp [flagGame, validA, validB, flagRule]
  · simp [flagGame, validA, validB]

lemma V_flag_r (x : X) (y : Y) (a : Option A ⊕ (ℤˣ ⊕ B)) (ha : a ≠ .inl none) :
    (flagGame G FD π').V (.inl x) (.inl y) a (.inl none) = false := by
  rcases a with (_ | a) | e
  · exact absurd rfl ha
  · simp [flagGame, validA, validB, flagRule]
  · simp [flagGame, validA]

lemma V_base (x : X) (y : Y) (a : A) (b : B) :
    (flagGame G FD π').V (.inl x) (.inl y) (.inl (some a)) (.inl (some b)) = G.V x y a b := by
  simp [flagGame, validA, validB, flagRule]

lemma V_invA_base (x : X) (r : Y ⊕ Fin 2) (e : ℤˣ ⊕ B) (b : Option B ⊕ (ℤˣ ⊕ A)) :
    (flagGame G FD π').V (.inl x) r (.inr e) b = false := by
  simp [flagGame, validA]

lemma V_invA_br (x : Fin 2) (r : Y ⊕ Fin 2) (o : Option A) (b : Option B ⊕ (ℤˣ ⊕ A)) :
    (flagGame G FD π').V (.inr x) r (.inl o) b = false := by
  simp [flagGame, validA]

lemma V_invB_base (y : Y) (q : X ⊕ Fin 2) (e : ℤˣ ⊕ A) (a : Option A ⊕ (ℤˣ ⊕ B)) :
    (flagGame G FD π').V q (.inl y) a (.inr e) = false := by
  simp [flagGame, validB]

lemma V_invB_br (y : Fin 2) (q : X ⊕ Fin 2) (o : Option B) (a : Option A ⊕ (ℤˣ ⊕ B)) :
    (flagGame G FD π').V q (.inr y) a (.inl o) = false := by
  simp [flagGame, validB]

lemma V_sign (x y : Fin 2) (s t : ℤˣ) :
    (flagGame G FD π').V (.inr x) (.inr y) (.inr (.inl s)) (.inr (.inl t)) =
      decide (s * t = sxy x y) := by
  simp [flagGame, validA, validB, flagRule]

/-- calibration of Alice's bridge `T_x` against `R = r_x` -/
lemma V_calA (x : Fin 2) (a : Option A ⊕ (ℤˣ ⊕ B)) (b : Option B ⊕ (ℤˣ ⊕ A))
    (h : (a ∈ ({.inr (.inl 1), .inr (.inl (-1))} : Finset (Option A ⊕ (ℤˣ ⊕ B))) ∧
      b ∉ ({.inl none, .inl (some (FD.bsel x))} : Finset (Option B ⊕ (ℤˣ ⊕ A)))) ∨
      (a ∉ ({.inr (.inl 1), .inr (.inl (-1))} : Finset (Option A ⊕ (ℤˣ ⊕ B))) ∧
      b ∈ ({.inl none, .inl (some (FD.bsel x))} : Finset (Option B ⊕ (ℤˣ ⊕ A))))) :
    (flagGame G FD π').V (.inr x) (.inl (FD.r x)) a b = false := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    push_neg at hb
    rcases ha with rfl | rfl <;>
    · rcases b with (_ | b) | e
      · exact absurd rfl hb.1
      · have : b ≠ FD.bsel x := fun h => hb.2 (by rw [h])
        simp [flagGame, validA, validB, flagRule, this]
      · simp [flagGame, validB]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    push_neg at ha
    rcases a with o | (s | b')
    · simp [flagGame, validA]
    · rcases Int.units_eq_one_or s with rfl | rfl
      · exact absurd rfl ha.1
      · exact absurd rfl ha.2
    · rcases hb with rfl | rfl
      · simp [flagGame, validA, validB, flagRule]
      · by_cases hb' : b' = FD.bsel x
        · simp [flagGame, validA, hb']
        · simp [flagGame, validA, validB, flagRule, hb', Ne.symm hb']

/-- calibration of Bob's bridge `U_y` against `Q = q_y` -/
lemma V_calB (y : Fin 2) (a : Option A ⊕ (ℤˣ ⊕ B)) (b : Option B ⊕ (ℤˣ ⊕ A))
    (h : (a ∈ ({.inl none, .inl (some (FD.asel y))} : Finset (Option A ⊕ (ℤˣ ⊕ B))) ∧
      b ∉ ({.inr (.inl 1), .inr (.inl (-1))} : Finset (Option B ⊕ (ℤˣ ⊕ A)))) ∨
      (a ∉ ({.inl none, .inl (some (FD.asel y))} : Finset (Option A ⊕ (ℤˣ ⊕ B))) ∧
      b ∈ ({.inr (.inl 1), .inr (.inl (-1))} : Finset (Option B ⊕ (ℤˣ ⊕ A))))) :
    (flagGame G FD π').V (.inl (FD.q y)) (.inr y) a b = false := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    push_neg at hb
    rcases b with o | (t | a')
    · simp [flagGame, validB]
    · rcases Int.units_eq_one_or t with rfl | rfl
      · exact absurd rfl hb.1
      · exact absurd rfl hb.2
    · rcases ha with rfl | rfl
      · simp [flagGame, validA, validB, flagRule]
      · by_cases ha' : a' = FD.asel y
        · simp [flagGame, validB, ha']
        · simp [flagGame, validA, validB, flagRule, ha', Ne.symm ha']
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    push_neg at ha
    rcases hb with rfl | rfl <;>
    · rcases a with (_ | a) | e
      · exact absurd rfl ha.1
      · have : a ≠ FD.asel y := fun h => ha.2 (by rw [h])
        simp [flagGame, validA, validB, flagRule, this]
      · simp [flagGame, validA]

end flagV

lemma perfect_zero_gen {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {dA dB : ℕ} (G : Game X Y A B) (hG : G.Valid) (S : Strategy (Fin dA) (Fin dB) X Y A B)
    (hS : winProb G S = 1) (q : X) (r : Y) (a : A) (b : B)
    (hl : G.V q r a b = false) : corr S.ψ (S.E q a) (S.F r b) = 0 := by
  classical
  have hnn : ∀ q r a b, 0 ≤ corr S.ψ (S.E q a) (S.F r b) := fun q r a b =>
    corr_nonneg _ ((S.E_povm q).1 a) ((S.F_povm r).1 b)
  have htot : ∑ q, ∑ r, G.π q r * ∑ a, ∑ b, corr S.ψ (S.E q a) (S.F r b) = 1 := by
    simp_rw [corr_sum, (S.E_povm _).2, (S.F_povm _).2, corr_one S.ψ S.ψ_unit, mul_one]
    exact hG.2
  have hlose : ∑ q, ∑ r, G.π q r * ∑ a, ∑ b,
      (if G.V q r a b then 0 else corr S.ψ (S.E q a) (S.F r b)) = 0 := by
    have h1 : ∀ q r, G.π q r * ∑ a, ∑ b,
        (if G.V q r a b then 0 else corr S.ψ (S.E q a) (S.F r b)) =
        G.π q r * ∑ a, ∑ b, corr S.ψ (S.E q a) (S.F r b) -
        G.π q r * ∑ a, ∑ b,
          (if G.V q r a b then corr S.ψ (S.E q a) (S.F r b) else 0) := by
      intro q r
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    simp_rw [h1, Finset.sum_sub_distrib]
    rw [htot]
    have := hS
    unfold winProb winProbOf at this
    rw [this, sub_self]
  have hterm : ∀ q r a b, 0 ≤ (if G.V q r a b then 0 else corr S.ψ (S.E q a) (S.F r b)) :=
    fun q r a b => by split_ifs; exact le_rfl; exact hnn q r a b
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => Finset.sum_nonneg fun r _ =>
    mul_nonneg (hG.1 _ _).le (Finset.sum_nonneg fun a _ => Finset.sum_nonneg
      fun b _ => hterm q r a b))).mp hlose q (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
    mul_nonneg (hG.1 _ _).le (Finset.sum_nonneg fun a _ => Finset.sum_nonneg
      fun b _ => hterm q r a b))).mp h2 r (Finset.mem_univ _)
  rw [mul_eq_zero] at h3
  rcases h3 with h3 | h3
  · exact absurd h3 (hG.1 q r).ne'
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg
      fun b _ => hterm q r a b)).mp h3 a (Finset.mem_univ _)
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hterm q r a b)).mp h4 b
    (Finset.mem_univ _)
  rw [hl] at h5
  simpa using h5



section core17a
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {G : Game X Y A B} {FD : FlagData X Y A B} {π' : X ⊕ Fin 2 → Y ⊕ Fin 2 → ℝ}
  {n : ℕ} {D : Matrix (Fin n) (Fin n) ℂ} (hD : D.PosDef)
  {E : X ⊕ Fin 2 → Option A ⊕ (ℤˣ ⊕ B) → Matrix (Fin n) (Fin n) ℂ}
  {F : Y ⊕ Fin 2 → Option B ⊕ (ℤˣ ⊕ A) → Matrix (Fin n) (Fin n) ℂ}
  (hE : ∀ q, IsPOVM (E q)) (hF : ∀ r, IsPOVM (F r))
  (hl : ∀ q r a b, (flagGame G FD π').V q r a b = false → E q a * D * F r b = 0)
include hD hE hF hl

lemma zeroA (q : X ⊕ Fin 2) (a : Option A ⊕ (ℤˣ ⊕ B)) (r : Y ⊕ Fin 2)
    (h : ∀ b, (flagGame G FD π').V q r a b = false) : E q a = 0 := by
  have h1 : E q a * D * (∑ b, F r b) = 0 := by
    rw [Matrix.mul_sum]; exact Finset.sum_eq_zero fun b _ => hl _ _ _ _ (h b)
  rw [(hF r).2, Matrix.mul_one] at h1
  exact posdef_right_cancel hD (by rw [h1, Matrix.zero_mul])

lemma zeroB (r : Y ⊕ Fin 2) (b : Option B ⊕ (ℤˣ ⊕ A)) (q : X ⊕ Fin 2)
    (h : ∀ a, (flagGame G FD π').V q r a b = false) : F r b = 0 := by
  have h1 : (∑ a, E q a) * D * F r b = 0 := by
    rw [Matrix.sum_mul, Matrix.sum_mul]; exact Finset.sum_eq_zero fun a _ => hl _ _ _ _ (h a)
  rw [(hE q).2, Matrix.one_mul] at h1
  exact posdef_left_cancel hD (by rw [h1, Matrix.mul_zero])

lemma cellF (q : X ⊕ Fin 2) (r : Y ⊕ Fin 2) (S : Finset (Option A ⊕ (ℤˣ ⊕ B)))
    (T : Finset (Option B ⊕ (ℤˣ ⊕ A)))
    (hd : ∀ a b, (a ∈ S ∧ b ∉ T) ∨ (a ∉ S ∧ b ∈ T) → (flagGame G FD π').V q r a b = false) :
    ∑ a ∈ S, E q a = ∑ b ∈ T, F r b ∧ IsStarProjection (∑ a ∈ S, E q a) ∧
      Commute (∑ a ∈ S, E q a) D :=
  lemma_14 D hD (E q) (F r) (hE q) (hF r) S T fun a b h => hl q r a b (hd a b h)

lemma flags17 : (∀ x, E (.inl x) (.inl none) = E (.inl (FD.q 0)) (.inl none)) ∧
    (∀ y, F (.inl y) (.inl none) = E (.inl (FD.q 0)) (.inl none)) ∧
    IsStarProjection (E (.inl (FD.q 0)) (.inl none)) ∧
    Commute (E (.inl (FD.q 0)) (.inl none)) D := by
  have h : ∀ x y, E (.inl x) (.inl none) = F (.inl y) (.inl none) ∧
      IsStarProjection (E (.inl x) (.inl none)) ∧ Commute (E (.inl x) (.inl none)) D := by
    intro x y
    have := cellF hD hE hF hl (.inl x) (.inl y) {.inl none} {.inl none} (fun a b hab => by
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [Finset.mem_singleton] at ha hb; subst ha; exact V_flag_l G FD π' x y b hb
      · rw [Finset.mem_singleton] at ha hb; subst hb; exact V_flag_r G FD π' x y a ha)
    simpa using this
  refine ⟨fun x => (h x (FD.r 0)).1.trans (h (FD.q 0) (FD.r 0)).1.symm,
    fun y => ((h (FD.q 0) y).1).symm, (h (FD.q 0) (FD.r 0)).2.1, (h (FD.q 0) (FD.r 0)).2.2⟩

end core17a


section cancel'
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}

lemma pd_left_cancel {ν : Type*} (hP : P.PosDef) {M N : Matrix ι ν ℂ}
    (h : P * M = P * N) : M = N := by
  have hu : IsUnit P.det := (hP.det_pos).ne'.isUnit
  have := congrArg (fun Z => P⁻¹ * Z) h
  simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hu] using this

lemma pd_right_cancel {ν : Type*} (hP : P.PosDef) {M N : Matrix ν ι ℂ}
    (h : M * P = N * P) : M = N := by
  have hu : IsUnit P.det := (hP.det_pos).ne'.isUnit
  have := congrArg (fun Z => Z * P⁻¹) h
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hu] using this

end cancel'

section sqrtu
open scoped Matrix.Norms.L2Operator MatrixOrder

/-- uniqueness of positive square roots -/
lemma psd_sq_unique {ι : Type*} [Fintype ι] [DecidableEq ι] {H K : Matrix ι ι ℂ}
    (hH : H.PosSemidef) (hK : K.PosSemidef) (h : H * H = K * K) : H = K := by
  calc H = CFC.sqrt (H * H) := (CFC.sqrt_mul_self H hH.nonneg).symm
    _ = CFC.sqrt (K * K) := by rw [h]
    _ = K := CFC.sqrt_mul_self K hK.nonneg

lemma exists_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    ∃ P : Matrix ι ι ℂ, P.PosSemidef ∧ P * P = M * Mᴴ := by
  have h0 : (0 : Matrix ι ι ℂ) ≤ M * Mᴴ := (Matrix.posSemidef_self_mul_conjTranspose M).nonneg
  refine ⟨CFC.sqrt (M * Mᴴ), ?_, CFC.sqrt_mul_sqrt_self _ h0⟩
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

end sqrtu


section core17b
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {G : Game X Y A B} {FD : FlagData X Y A B} {π' : X ⊕ Fin 2 → Y ⊕ Fin 2 → ℝ}
  {n : ℕ} {D : Matrix (Fin n) (Fin n) ℂ} (hD : D.PosDef)
  {E : X ⊕ Fin 2 → Option A ⊕ (ℤˣ ⊕ B) → Matrix (Fin n) (Fin n) ℂ}
  {F : Y ⊕ Fin 2 → Option B ⊕ (ℤˣ ⊕ A) → Matrix (Fin n) (Fin n) ℂ}
  (hE : ∀ q, IsPOVM (E q)) (hF : ∀ r, IsPOVM (F r))
  (hl : ∀ q r a b, (flagGame G FD π').V q r a b = false → E q a * D * F r b = 0)
include hD hE hF hl

set_option maxHeartbeats 1000000 in
theorem corner17 (hG : G.Valid)
    (hST : ∀ (dA dB : ℕ) (S : Strategy (Fin dA) (Fin dB) X Y A B), winProb G S = 1 →
      SelfTest S (maxEntState FD.d) FD.P (fun y b => conjEff (FD.Q y b)))
    (hQH : ∀ y b, (FD.Q y b)ᴴ = FD.Q y b) (hd : 0 < FD.d) :
    ∃ (m : ℕ) (Wm : Matrix (Fin FD.d × Fin m) (Fin n) ℂ) (DK : Matrix (Fin m) (Fin m) ℂ),
      Wm * Wmᴴ = 1 ∧ Wmᴴ * Wm = 1 - E (.inl (FD.q 0)) (.inl none) ∧ DK.PosDef ∧
      (∀ x a, E (.inl x) (.inl (some a)) =
        Wmᴴ * (FD.P x a ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Wm) ∧
      (∀ y b, F (.inl y) (.inl (some b)) =
        Wmᴴ * (FD.Q y b ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Wm) ∧
      Wm * D * Wmᴴ = (1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ DK := by
  classical
  obtain ⟨hxi, hyj, hPf, hPfD⟩ := flags17 hD hE hF hl
  set Pf := E (.inl (FD.q 0)) (.inl none) with hPfdef
  have hPfH : Pfᴴ = Pf := (Matrix.star_eq_conjTranspose Pf).symm.trans hPf.isSelfAdjoint.star_eq
  have hPfP : Pf * Pf = Pf := hPf.isIdempotentElem
  have hEinv : ∀ x e, E (.inl x) (.inr e) = 0 := fun x e =>
    zeroA hD hE hF hl _ _ (.inr 0) (fun b => V_invA_base G FD π' x _ e b)
  have hFinv : ∀ y e, F (.inl y) (.inr e) = 0 := fun y e =>
    zeroB hD hE hF hl _ _ (.inr 0) (fun a => V_invB_base G FD π' y _ e a)
  have hprojE : ∀ x, IsStarProjection
      (∑ a ∈ ({.inl none} : Finset (Option A ⊕ (ℤˣ ⊕ B))), E (.inl x) a) := by
    intro x; rw [Finset.sum_singleton, hxi]; exact hPf
  have hprojF : ∀ y, IsStarProjection
      (∑ b ∈ ({.inl none} : Finset (Option B ⊕ (ℤˣ ⊕ A))), F (.inl y) b) := by
    intro y; rw [Finset.sum_singleton, hyj]; exact hPf
  have hEPf' : ∀ x a, Pf * E (.inl x) (.inl (some a)) = 0 := by
    intro x a
    have := povm_ortho (hE (.inl x)) {.inl none} (hprojE x) (a := .inl none)
      (b := .inl (some a)) (by simp) (by simp)
    rwa [hxi] at this
  have hEPf : ∀ x a, E (.inl x) (.inl (some a)) * Pf = 0 := by
    intro x a
    have := congrArg Matrix.conjTranspose (hEPf' x a)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, ((hE _).1 _).1.eq, hPfH] at this
  have hPfF : ∀ y b, Pf * F (.inl y) (.inl (some b)) = 0 := by
    intro y b
    have := povm_ortho (hF (.inl y)) {.inl none} (hprojF y) (a := .inl none)
      (b := .inl (some b)) (by simp) (by simp)
    rwa [hyj] at this
  have hPfF' : ∀ y b, F (.inl y) (.inl (some b)) * Pf = 0 := by
    intro y b
    have := congrArg Matrix.conjTranspose (hPfF y b)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, ((hF _).1 _).1.eq, hPfH] at this
  have hsumE : ∀ x, ∑ a, E (.inl x) (.inl (some a)) = 1 - Pf := by
    intro x
    have := (hE (.inl x)).2
    rw [Fintype.sum_sum_type, Fintype.sum_option, hxi,
      Finset.sum_eq_zero (fun e _ => hEinv x e), add_zero] at this
    rw [← this, add_sub_cancel_left]
  have hsumF : ∀ y, ∑ b, F (.inl y) (.inl (some b)) = 1 - Pf := by
    intro y
    have := (hF (.inl y)).2
    rw [Fintype.sum_sum_type, Fintype.sum_option, hyj,
      Finset.sum_eq_zero (fun e _ => hFinv y e), add_zero] at this
    rw [← this, add_sub_cancel_left]
  have hQH' : (1 - Pf).IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPfH]
  have hQQ : (1 - Pf) * (1 - Pf) = 1 - Pf := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPfP, sub_self, sub_zero]
  have hEsand : ∀ x a, (1 - Pf) * E (.inl x) (.inl (some a)) * (1 - Pf) =
      E (.inl x) (.inl (some a)) := by
    intro x a
    rw [Matrix.sub_mul, Matrix.one_mul, hEPf', sub_zero, Matrix.mul_sub, Matrix.mul_one, hEPf,
      sub_zero]
  have hFsand : ∀ y b, (1 - Pf) * F (.inl y) (.inl (some b)) * (1 - Pf) =
      F (.inl y) (.inl (some b)) := by
    intro y b
    rw [Matrix.sub_mul, Matrix.one_mul, hPfF, sub_zero, Matrix.mul_sub, Matrix.mul_one, hPfF',
      sub_zero]
  obtain ⟨n', Vm, hVV, hVVQ⟩ := proj_isometry hQH' hQQ
  by_cases hn' : n' = 0
  · subst hn'
    have hVm0 : Vm * Vmᴴ = 0 := by ext i j; simp [Matrix.mul_apply]
    have hQ0 : 1 - Pf = 0 := hVVQ.symm.trans hVm0
    refine ⟨0, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i; exact i.2.elim0
    · rw [hQ0]; simp
    · refine ⟨?_, fun x hx => (hx (Subsingleton.elim _ _)).elim⟩
      ext i; exact i.elim0
    · intro x a; rw [← hEsand, hQ0]; simp
    · intro y b; rw [← hFsand, hQ0]; simp
    · ext i; exact i.2.elim0
  have hn'pos : 0 < n' := Nat.pos_of_ne_zero hn'
  have hVinj : Function.Injective Vm.mulVec := by
    intro u v huv
    have := congrArg (fun w => Vmᴴ *ᵥ w) huv
    simpa [Matrix.mulVec_mulVec, hVV] using this
  obtain ⟨Dm, hDm⟩ : ∃ M, M = Vmᴴ * D * Vm := ⟨_, rfl⟩
  have hDmpos : Dm.PosDef := hDm ▸ hD.conjTranspose_mul_mul_same hVinj
  have hDmH : Dmᴴ = Dm := hDmpos.1.eq
  set A' : X → A → Matrix (Fin n') (Fin n') ℂ :=
    fun x a => Vmᴴ * E (.inl x) (.inl (some a)) * Vm with hA'
  set Bt : Y → B → Matrix (Fin n') (Fin n') ℂ :=
    fun y b => Vmᴴ * F (.inl y) (.inl (some b)) * Vm with hBt
  have hA'povm : ∀ x, IsPOVM (A' x) := fun x =>
    ⟨fun a => ((hE _).1 _).conjTranspose_mul_mul_same Vm, by
      simp only [A']; rw [← Matrix.sum_mul, ← Matrix.mul_sum, hsumE, ← hVVQ]
      simp only [← Matrix.mul_assoc]; rw [hVV, Matrix.one_mul, hVV]⟩
  have hB'povm : ∀ y, IsPOVM (fun b => (Bt y b)ᵀ) := fun y =>
    ⟨fun b => (((hF _).1 _).conjTranspose_mul_mul_same Vm).transpose, by
      rw [← Matrix.transpose_sum]; simp only [Bt]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, hsumF, ← hVVQ]
      simp only [← Matrix.mul_assoc]; rw [hVV, Matrix.one_mul, hVV, Matrix.transpose_one]⟩
  -- the corner state
  have htrpos : 0 < (Dm * Dmᴴ).trace.re := by
    rw [← trace_normSq]
    have h00 : Dm ⟨0, hn'pos⟩ ⟨0, hn'pos⟩ ≠ 0 := (hDmpos.diag_pos (i := ⟨0, hn'pos⟩)).ne'
    have h0 : 0 < ‖Dm ⟨0, hn'pos⟩ ⟨0, hn'pos⟩‖ ^ 2 := by positivity
    calc 0 < ‖Dm ⟨0, hn'pos⟩ ⟨0, hn'pos⟩‖ ^ 2 := h0
      _ ≤ ∑ p : Fin n' × Fin n', ‖Dm p.1 p.2‖ ^ 2 :=
        Finset.single_le_sum (f := fun p : Fin n' × Fin n' => ‖Dm p.1 p.2‖ ^ 2)
          (fun p _ => by positivity) (Finset.mem_univ (⟨0, hn'pos⟩, ⟨0, hn'pos⟩))
  set N : ℝ := Real.sqrt ((Dm * Dmᴴ).trace.re) with hN
  have hNpos : 0 < N := Real.sqrt_pos.mpr htrpos
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  let ψ' : Fin n' × Fin n' → ℂ := fun p => Dm p.1 p.2 / (N : ℂ)
  have hψ' : IsUnitVec ψ' := by
    unfold IsUnitVec
    simp only [ψ', norm_div, Complex.norm_real, div_pow]
    rw [← Finset.sum_div, trace_normSq, Real.norm_of_nonneg hNpos.le, hN,
      Real.sq_sqrt htrpos.le, div_self htrpos.ne']
  let S' : Strategy (Fin n') (Fin n') X Y A B :=
    ⟨ψ', hψ', A', hA'povm, fun y b => (Bt y b)ᵀ, hB'povm⟩
  have hcoeff : coeffMat ψ' = (1 / (N : ℂ)) • Dm := by
    ext i j; simp [coeffMat, ψ', div_eq_inv_mul]
  have hstarN : star (1 / (N : ℂ)) = 1 / (N : ℂ) := by
    have : star (N : ℂ) = (N : ℂ) := Complex.conj_ofReal _
    rw [star_div₀, star_one, this]
  have hQD : (1 - Pf) * D = D * (1 - Pf) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPfD.eq]
  have hlose : ∀ x y a b, G.V x y a b = false → A' x a * Dm * Bt y b = 0 := by
    intro x y a b hv
    have h0 := hl _ _ _ _ ((V_base G FD π' x y a b).trans hv)
    have mid : E (.inl x) (.inl (some a)) * ((1 - Pf) * D * (1 - Pf)) *
        F (.inl y) (.inl (some b)) = E (.inl x) (.inl (some a)) * D * F (.inl y) (.inl (some b)) := by
      rw [hQD, Matrix.mul_assoc D, hQQ]
      rw [show E (.inl x) (.inl (some a)) * (D * (1 - Pf)) * F (.inl y) (.inl (some b)) =
        E (.inl x) (.inl (some a)) * D * ((1 - Pf) * F (.inl y) (.inl (some b))) by
          simp only [Matrix.mul_assoc]]
      rw [Matrix.sub_mul, Matrix.one_mul, hPfF, sub_zero]
    calc A' x a * Dm * Bt y b = Vmᴴ * (E (.inl x) (.inl (some a)) * ((Vm * Vmᴴ) * D * (Vm * Vmᴴ)) *
          F (.inl y) (.inl (some b))) * Vm := by simp only [A', Bt, hDm, Matrix.mul_assoc]
      _ = 0 := by rw [hVVQ, mid, h0, Matrix.mul_zero, Matrix.zero_mul]
  have hcorr0 : ∀ x y a b, G.V x y a b = false → corr ψ' (A' x a) ((Bt y b)ᵀ) = 0 := by
    intro x y a b hv
    unfold corr
    rw [corr_trace, hcoeff, Matrix.transpose_transpose, Matrix.conjTranspose_smul, hDmH, hstarN]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [hlose x y a b hv]; simp
  have hwin : winProb G S' = 1 := by
    show winProbOf G ψ' A' (fun y b => (Bt y b)ᵀ) = 1
    unfold winProbOf
    calc ∑ x, ∑ y, G.π x y * ∑ a, ∑ b,
          (if G.V x y a b then corr ψ' (A' x a) ((Bt y b)ᵀ) else 0)
        = ∑ x, ∑ y, G.π x y * ∑ a, ∑ b, corr ψ' (A' x a) ((Bt y b)ᵀ) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          split_ifs with h
          · rfl
          · rw [hcorr0 x y a b (by simpa using h)]
      _ = 1 := by
          simp_rw [corr_sum, (hA'povm _).2, (hB'povm _).2, corr_one ψ' hψ', mul_one]
          exact hG.2
  obtain ⟨m, WA, WB, aux, haux, hsA, hsB, hstate, hmA, hmB⟩ := hST n' n' S' hwin
  -- the identifications are unitaries
  have hcc : (1 / (N : ℂ)) * (1 / (N : ℂ)) ≠ 0 := mul_ne_zero (one_div_ne_zero hNne)
    (one_div_ne_zero hNne)
  have hXX' : WAᴴ * WA = 1 := by
    have h1 := hsA.2.2.2.1
    have hρ : reducedA S'.ψ = ((1 / (N : ℂ)) * (1 / (N : ℂ))) • (Dm * Dm) := by
      show coeffMat ψ' * (coeffMat ψ')ᴴ = _
      rw [hcoeff, Matrix.conjTranspose_smul, hDmH, hstarN, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]
    rw [hρ, Matrix.mul_smul] at h1
    have h2 := smul_right_injective _ hcc h1
    refine pd_right_cancel hDmpos (pd_right_cancel hDmpos ?_)
    rw [Matrix.one_mul, Matrix.mul_assoc, h2]
  have hDmT : (Dmᵀ).PosDef := hDmpos.transpose
  have hDmconj : Dm.map (starRingEnd ℂ) = Dmᵀ := by
    ext i j
    have h := congrFun (congrFun hDmH j) i
    simp only [Matrix.conjTranspose_apply] at h
    simpa [Matrix.transpose_apply] using h
  have hYY0 : WBᴴ * WB = 1 := by
    have h1 := hsB.2.2.2.1
    have hρ : reducedB S'.ψ = ((1 / (N : ℂ)) * (1 / (N : ℂ))) • (Dmᵀ * Dmᵀ) := by
      show (coeffMat ψ')ᵀ * (coeffMat ψ').map (starRingEnd ℂ) = _
      have hmapc : ((1 / (N : ℂ)) • Dm).map (starRingEnd ℂ) = (1 / (N : ℂ)) • Dmᵀ := by
        rw [← hDmconj]; ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
        congr 1
      rw [hcoeff, Matrix.transpose_smul, hmapc, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hρ, Matrix.mul_smul] at h1
    have h2 := smul_right_injective _ hcc h1
    refine pd_right_cancel hDmT (pd_right_cancel hDmT ?_)
    rw [Matrix.one_mul, Matrix.mul_assoc, h2]
  set X := WA with hXdef
  have hXX : X * Xᴴ = 1 := hsA.1
  set Y := WB.map (starRingEnd ℂ) with hYdef
  have hYct : Yᴴ = WBᵀ := by ext i j; simp [hYdef, Matrix.conjTranspose_apply]
  have hYY : Y * Yᴴ = 1 := by
    rw [hYdef, map_conj_ct, ← Matrix.map_mul, hsB.1]; exact Matrix.map_one _ (by simp) (by simp)
  have hYY' : Yᴴ * Y = 1 := by
    rw [hYdef, map_conj_ct, ← Matrix.map_mul, hYY0]; exact Matrix.map_one _ (by simp) (by simp)
  -- the state equation
  set Aux : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun k k' => aux (k, k') with hAux
  have hst : X * coeffMat ψ' * WBᵀ =
      ((Real.sqrt FD.d : ℂ)⁻¹) • ((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ Aux) := by
    ext ⟨h, k⟩ ⟨h', k'⟩
    rw [← kron_mulVec]
    have := hstate h k h' k'
    simp only [S'] at this
    rw [this]
    simp only [maxEntState, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      hAux, Matrix.of_apply, smul_eq_mul]
    split_ifs <;> simp
  set M : Matrix (Fin m) (Fin m) ℂ := ((N : ℂ) * (Real.sqrt FD.d : ℂ)⁻¹) • Aux with hM
  have hXDY : X * Dm * Yᴴ = (1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ M := by
    rw [hcoeff, ← hYct] at hst
    rw [Matrix.mul_smul, Matrix.smul_mul] at hst
    have := congrArg (fun Z => (N : ℂ) • Z) hst
    simp only [smul_smul] at this
    rw [mul_one_div_cancel hNne, one_smul] at this
    rw [this, hM, Matrix.kronecker_smul]
  -- polar decomposition: a common frame for both parties
  have hXinj : Function.Injective (Xᴴ).mulVec := by
    intro u v huv
    have := congrArg (fun w => X *ᵥ w) huv
    simpa [Matrix.mulVec_mulVec, hXX] using this
  have hHpos : (X * Dm * Xᴴ).PosDef := by
    have := hDmpos.conjTranspose_mul_mul_same hXinj
    rwa [Matrix.conjTranspose_conjTranspose] at this
  have hH1 : X * Dm * Xᴴ = ((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ M) * (Y * Xᴴ) := by
    rw [← hXDY]
    calc X * Dm * Xᴴ = X * Dm * (Yᴴ * Y) * Xᴴ := by rw [hYY', Matrix.mul_one]
      _ = X * Dm * Yᴴ * (Y * Xᴴ) := by simp only [Matrix.mul_assoc]
  have hHH : (X * Dm * Xᴴ) * (X * Dm * Xᴴ) =
      (1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ (M * Mᴴ) := by
    have hHh : (X * Dm * Xᴴ)ᴴ = X * Dm * Xᴴ := hHpos.1.eq
    calc (X * Dm * Xᴴ) * (X * Dm * Xᴴ) = (X * Dm * Xᴴ) * (X * Dm * Xᴴ)ᴴ := by rw [hHh]
      _ = (((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ M) * (Y * Xᴴ)) *
          (((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ M) * (Y * Xᴴ))ᴴ := by rw [hH1]
      _ = ((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ M) * (Y * (Xᴴ * X) * Yᴴ) *
          ((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ M)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = _ := by
          rw [hXX', Matrix.mul_one, hYY, Matrix.mul_one, Matrix.conjTranspose_kronecker,
            Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  obtain ⟨Pm, hPmpsd, hPmsq⟩ := exists_sqrt M
  have hKpsd : ((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ Pm).PosSemidef :=
    Matrix.PosSemidef.kronecker Matrix.PosSemidef.one hPmpsd
  have hHK : X * Dm * Xᴴ = (1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ Pm := by
    refine psd_sq_unique hHpos.posSemidef hKpsd ?_
    rw [hHH, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPmsq]
  have hKpos : ((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ Pm).PosDef := hHK ▸ hHpos
  have hPmpos : Pm.PosDef := by
    rw [hPmpsd.posDef_iff_det_ne_zero]
    intro h0
    have h1 := hKpos.det_pos
    rw [Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, h0,
      zero_pow (by simp; omega)] at h1
    exact lt_irrefl _ h1
  have hPmu : IsUnit Pm.det := hPmpos.det_pos.ne'.isUnit
  set R : Matrix (Fin m) (Fin m) ℂ := Pm⁻¹ * M with hR
  have hXY : X * Yᴴ = (1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ R := by
    refine pd_left_cancel hKpos ?_
    have lhs : ((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ Pm) * (X * Yᴴ) =
        (1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ M := by
      rw [← hHK, ← hXDY]
      calc X * Dm * Xᴴ * (X * Yᴴ) = X * Dm * (Xᴴ * X) * Yᴴ := by simp only [Matrix.mul_assoc]
        _ = X * Dm * Yᴴ := by rw [hXX', Matrix.mul_one]
    have rhs : ((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ Pm) *
        ((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ R) =
        (1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ M := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hR, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv Pm hPmu, Matrix.one_mul]
    rw [lhs, rhs]
  have hRR : R * Rᴴ = 1 := by
    have h1 : (X * Yᴴ) * (X * Yᴴ)ᴴ = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc X * Yᴴ * (Y * Xᴴ) = X * (Yᴴ * Y) * Xᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hYY', Matrix.mul_one, hXX]
    rw [hXY, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul] at h1
    ext i j
    have := congrFun (congrFun h1 (⟨0, hd⟩, i)) (⟨0, hd⟩, j)
    simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using this
  -- the measurement operators in the common frame
  have hAform : ∀ x a, A' x a = Xᴴ * (FD.P x a ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * X := by
    intro x a
    have h : X * A' x a * Xᴴ = FD.P x a ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) := hmA x a
    calc A' x a = (Xᴴ * X) * A' x a * (Xᴴ * X) := by rw [hXX', Matrix.one_mul, Matrix.mul_one]
      _ = Xᴴ * (X * A' x a * Xᴴ) * X := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h]
  have hYt : WBᴴᵀ = Y := by ext i j; simp [hYdef, Matrix.conjTranspose_apply]
  have hBform : ∀ y b, Bt y b = Xᴴ * (FD.Q y b ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * X := by
    intro y b
    have h : WB * (Bt y b)ᵀ * WBᴴ = conjEff (FD.Q y b) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) :=
      hmB y b
    have h2 : Y * Bt y b * Yᴴ = FD.Q y b ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) := by
      have := congrArg Matrix.transpose h
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hYt,
        ← hYct] at this
      rw [Matrix.mul_assoc, this]
      ext ⟨h1, k1⟩ ⟨h2, k2⟩
      have hq := congrFun (congrFun (hQH y b) h1) h2
      simp only [Matrix.conjTranspose_apply] at hq
      simp only [Matrix.transpose_apply, Matrix.kroneckerMap_apply, conjEff, Matrix.map_apply,
        Matrix.one_apply]
      rw [show (starRingEnd ℂ) (FD.Q y b h2 h1) = FD.Q y b h1 h2 from hq]
      by_cases hk : k1 = k2
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    have hY1 : Yᴴ = Xᴴ * ((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ R) := by
      rw [← hXY, ← Matrix.mul_assoc, hXX', Matrix.one_mul]
    have hY2 : Y = ((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ Rᴴ) * X := by
      have := congrArg Matrix.conjTranspose hY1
      rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one] at this
      exact this
    calc Bt y b = (Yᴴ * Y) * Bt y b * (Yᴴ * Y) := by rw [hYY', Matrix.one_mul, Matrix.mul_one]
      _ = Yᴴ * (Y * Bt y b * Yᴴ) * Y := by simp only [Matrix.mul_assoc]
      _ = Xᴴ * (((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ R) *
            (FD.Q y b ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
            ((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ Rᴴ)) * X := by
          rw [h2, hY1, hY2]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
            Matrix.mul_one, Matrix.mul_one, hRR]
  refine ⟨m, X * Vmᴴ, Pm, ?_, ?_, hPmpos, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc X * Vmᴴ * (Vm * Xᴴ) = X * (Vmᴴ * Vm) * Xᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVV, Matrix.mul_one, hXX]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Vm * Xᴴ * (X * Vmᴴ) = Vm * (Xᴴ * X) * Vmᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 - Pf := by rw [hXX', Matrix.mul_one, hVVQ]
  · intro x a
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc E (.inl x) (.inl (some a)) = (1 - Pf) * E (.inl x) (.inl (some a)) * (1 - Pf) :=
          (hEsand x a).symm
      _ = Vm * A' x a * Vmᴴ := by rw [← hVVQ]; simp only [A', Matrix.mul_assoc]
      _ = _ := by rw [hAform]; simp only [Matrix.mul_assoc]
  · intro y b
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc F (.inl y) (.inl (some b)) = (1 - Pf) * F (.inl y) (.inl (some b)) * (1 - Pf) :=
          (hFsand y b).symm
      _ = Vm * Bt y b * Vmᴴ := by rw [← hVVQ]; simp only [Bt, Matrix.mul_assoc]
      _ = _ := by rw [hBform]; simp only [Matrix.mul_assoc]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← hHK, hDm]
    simp only [Matrix.mul_assoc]

end core17b

lemma sign_alg {ι : Type*} [Fintype ι] (E0 E1 F0 F1 D : Matrix ι ι ℂ) (s : ℂ)
    (h : (s = 1 ∧ E0 * D * F1 = 0 ∧ E1 * D * F0 = 0) ∨
      (s = -1 ∧ E0 * D * F0 = 0 ∧ E1 * D * F1 = 0)) :
    (E0 - E1) * D * (F0 - F1) = s • ((E0 + E1) * D * (F0 + F1)) ∧
    (E0 - E1) * D * (F0 + F1) = s • ((E0 + E1) * D * (F0 - F1)) := by
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, h1, h2, one_smul]
    constructor <;> abel
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, h1, h2, neg_smul,
      one_smul]
    constructor <;> abel


section core17c
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {G : Game X Y A B} {FD : FlagData X Y A B} {π' : X ⊕ Fin 2 → Y ⊕ Fin 2 → ℝ}
  {n : ℕ} {D : Matrix (Fin n) (Fin n) ℂ} (hD : D.PosDef)
  {E : X ⊕ Fin 2 → Option A ⊕ (ℤˣ ⊕ B) → Matrix (Fin n) (Fin n) ℂ}
  {F : Y ⊕ Fin 2 → Option B ⊕ (ℤˣ ⊕ A) → Matrix (Fin n) (Fin n) ℂ}
  (hE : ∀ q, IsPOVM (E q)) (hF : ∀ r, IsPOVM (F r))
  (hl : ∀ q r a b, (flagGame G FD π').V q r a b = false → E q a * D * F r b = 0)
include hD hE hF hl

theorem core_pre17 (c : ℝ) (hc : 0 < c) (hG : G.Valid)
    (hST : ∀ (dA dB : ℕ) (S : Strategy (Fin dA) (Fin dB) X Y A B), winProb G S = 1 →
      SelfTest S (maxEntState FD.d) FD.P (fun y b => conjEff (FD.Q y b)))
    (hQH : ∀ y b, (FD.Q y b)ᴴ = FD.Q y b) (hd : 0 < FD.d)
    (hQw : ∀ x, FD.Q (FD.r x) (FD.bsel x) = ketBra (FD.w x))
    (hPv : ∀ y, FD.P (FD.q y) (FD.asel y) = ketBra (FD.v y))
    (hwu : ∀ x, star (FD.w x) ⬝ᵥ FD.w x = 1) (hvu : ∀ y, star (FD.v y) ⬝ᵥ FD.v y = 1)
    (hwv : ∀ x y, star (FD.w x) ⬝ᵥ FD.v y = (c : ℂ) * signC (sxy x y)) :
    ∃ (m l : ℕ) (Wm : Matrix (Fin FD.d × Fin m) (Fin n) ℂ)
      (Vf : Matrix (Fin n) (Fin l) ℂ) (DK : Matrix (Fin m) (Fin m) ℂ)
      (Df : Matrix (Fin l) (Fin l) ℂ) (U V : Matrix (Fin m) (Fin l) ℂ),
      Wm * Wmᴴ = 1 ∧ Vfᴴ * Vf = 1 ∧ Wm * Vf = 0 ∧ Vf * Vfᴴ + Wmᴴ * Wm = 1 ∧
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      D = Vf * Df * Vfᴴ + Wmᴴ * ((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ DK) * Wm ∧
      Uᴴ * DK * V = (1 / (c : ℂ)) • Df ∧ U * Df * Vᴴ = (c : ℂ) • DK ∧
      Dfᴴ = Df ∧ DKᴴ = DK := by
  classical
  obtain ⟨hxi, hyj, hPf, hPfD⟩ := flags17 hD hE hF hl
  obtain ⟨m, Wm, DK, hWW, hWW', hDK, hER, hFC, hWD⟩ :=
    corner17 hD hE hF hl hG hST hQH hd
  set Pf := E (.inl (FD.q 0)) (.inl none) with hPfdef
  have hPfH : Pfᴴ = Pf := (Matrix.star_eq_conjTranspose Pf).symm.trans hPf.isSelfAdjoint.star_eq
  have hPfP : Pf * Pf = Pf := hPf.isIdempotentElem
  obtain ⟨l, Vf, hVV, hVVP⟩ := proj_isometry (P := Pf) hPfH hPfP
  have hDH : Dᴴ = D := hD.1.eq
  have hDKH : DKᴴ = DK := hDK.1.eq
  have hcomp : Vf * Vfᴴ + Wmᴴ * Wm = 1 := by rw [hVVP, hWW']; abel
  have hWPf : Wm * Pf = 0 := by
    have : Wm * (Wmᴴ * Wm) = Wm := by rw [← Matrix.mul_assoc, hWW, Matrix.one_mul]
    rw [hWW', Matrix.mul_sub, Matrix.mul_one] at this
    have h2 : Wm - Wm * Pf = Wm - 0 := by rw [this, sub_zero]
    exact sub_right_injective h2
  have hWVf : Wm * Vf = 0 := by
    have : Vf = Pf * Vf := by rw [← hVVP, Matrix.mul_assoc, hVV, Matrix.mul_one]
    rw [this, ← Matrix.mul_assoc, hWPf, Matrix.zero_mul]
  have hPfWm : Pf * Wmᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hWPf
    rwa [Matrix.conjTranspose_mul, hPfH, Matrix.conjTranspose_zero] at this
  have hVfWm : Vfᴴ * Wmᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hWVf
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at this
  have hDWm : D * Wmᴴ = Wmᴴ * ((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ DK) := by
    calc D * Wmᴴ = (Vf * Vfᴴ + Wmᴴ * Wm) * D * Wmᴴ := by rw [hcomp, Matrix.one_mul]
      _ = Pf * D * Wmᴴ + Wmᴴ * (Wm * D * Wmᴴ) := by
          rw [hVVP, Matrix.add_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = Wmᴴ * ((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ DK) := by
          rw [hPfD.eq, Matrix.mul_assoc, hPfWm, Matrix.mul_zero, zero_add, hWD]
  obtain ⟨Df, hDfdef⟩ : ∃ M, M = Vfᴴ * D * Vf := ⟨_, rfl⟩
  have hVinj : Function.Injective Vf.mulVec := by
    intro x y hxy
    have := congrArg (fun v => Vfᴴ *ᵥ v) hxy
    simpa [Matrix.mulVec_mulVec, hVV] using this
  have hDf : Df.PosDef := hDfdef ▸ hD.conjTranspose_mul_mul_same hVinj
  have hDfH : Dfᴴ = Df := hDf.1.eq
  have hDVf : D * Vf = Vf * Df := by
    have h1 : Vf = Pf * Vf := by rw [← hVVP, Matrix.mul_assoc, hVV, Matrix.mul_one]
    calc D * Vf = D * Pf * Vf := by rw [Matrix.mul_assoc, ← h1]
      _ = Vf * Df := by rw [← hPfD.eq, ← hVVP]; simp only [hDfdef, Matrix.mul_assoc]
  have hDdec : D = Vf * Df * Vfᴴ + Wmᴴ * ((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ DK) * Wm := by
    calc D = D * (Vf * Vfᴴ + Wmᴴ * Wm) := by rw [hcomp, Matrix.mul_one]
      _ = D * Vf * Vfᴴ + D * Wmᴴ * Wm := by rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hDVf, hDWm]
  -- the isometries onto `|w_x⟩ ⊗ K` and `|v_y⟩ ⊗ K`
  set Jc : Fin 2 → Matrix (Fin n) (Fin m) ℂ := fun x => Wmᴴ * kvec (m := m) (FD.w x) with hJc
  set Jr : Fin 2 → Matrix (Fin n) (Fin m) ℂ := fun y => Wmᴴ * kvec (m := m) (FD.v y) with hJr
  have hJcJc : ∀ x, (Jc x)ᴴ * Jc x = 1 := fun x => by
    simp only [hJc, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wm, hWW, Matrix.one_mul, kvec_ct_kvec, hwu,
      one_smul]
  have hJrJr : ∀ y, (Jr y)ᴴ * Jr y = 1 := fun y => by
    simp only [hJr, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wm, hWW, Matrix.one_mul, kvec_ct_kvec, hvu,
      one_smul]
  have hJcJr : ∀ x y, (Jc x)ᴴ * Jr y = ((c : ℂ) * signC (sxy x y)) • 1 := fun x y => by
    simp only [hJc, hJr, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wm, hWW, Matrix.one_mul, kvec_ct_kvec, hwv]
  have hVJc : ∀ x, Vfᴴ * Jc x = 0 := fun x => by
    simp only [hJc]; rw [← Matrix.mul_assoc, hVfWm, Matrix.zero_mul]
  have hVJr : ∀ y, Vfᴴ * Jr y = 0 := fun y => by
    simp only [hJr]; rw [← Matrix.mul_assoc, hVfWm, Matrix.zero_mul]
  have hDJc : ∀ x, D * Jc x = Jc x * DK := fun x => by
    simp only [hJc]; rw [← Matrix.mul_assoc, hDWm, Matrix.mul_assoc, kron1_kvec,
      Matrix.mul_assoc]
  have hDJr : ∀ y, D * Jr y = Jr y * DK := fun y => by
    simp only [hJr]; rw [← Matrix.mul_assoc, hDWm, Matrix.mul_assoc, kron1_kvec,
      Matrix.mul_assoc]
  have hPic : ∀ x, F (.inl (FD.r x)) (.inl (some (FD.bsel x))) = Jc x * (Jc x)ᴴ := fun x => by
    rw [hFC, hQw, ← kvec_mul_ct]
    simp only [hJc, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hPir : ∀ y, E (.inl (FD.q y)) (.inl (some (FD.asel y))) = Jr y * (Jr y)ᴴ := fun y => by
    rw [hER, hPv, ← kvec_mul_ct]
    simp only [hJr, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hne1 : (Sum.inr (Sum.inl 1) : Option A ⊕ (ℤˣ ⊕ B)) ≠ Sum.inr (Sum.inl (-1)) := by
    simp only [ne_eq, Sum.inr.injEq, Sum.inl.injEq]; decide
  have hne1' : (Sum.inr (Sum.inl 1) : Option B ⊕ (ℤˣ ⊕ A)) ≠ Sum.inr (Sum.inl (-1)) := by
    simp only [ne_eq, Sum.inr.injEq, Sum.inl.injEq]; decide
  -- bridges
  have hbrA : ∀ x, E (.inr x) (.inr (.inl 1)) + E (.inr x) (.inr (.inl (-1))) =
      Vf * Vfᴴ + Jc x * (Jc x)ᴴ ∧
      IsStarProjection (E (.inr x) (.inr (.inl 1)) + E (.inr x) (.inr (.inl (-1)))) := by
    intro x
    have h := cellF hD hE hF hl (.inr x) (.inl (FD.r x)) {.inr (.inl 1), .inr (.inl (-1))}
      {.inl none, .inl (some (FD.bsel x))} (fun a b hab => V_calA G FD π' x a b hab)
    rw [Finset.sum_pair hne1, Finset.sum_pair (by simp)] at h
    refine ⟨?_, h.2.1⟩
    rw [h.1, hyj, hPic, hVVP]
  have hbrB : ∀ y, F (.inr y) (.inr (.inl 1)) + F (.inr y) (.inr (.inl (-1))) =
      Vf * Vfᴴ + Jr y * (Jr y)ᴴ ∧
      IsStarProjection (F (.inr y) (.inr (.inl 1)) + F (.inr y) (.inr (.inl (-1)))) := by
    intro y
    have h := cellF hD hE hF hl (.inl (FD.q y)) (.inr y) {.inl none, .inl (some (FD.asel y))}
      {.inr (.inl 1), .inr (.inl (-1))} (fun a b hab => V_calB G FD π' y a b hab)
    rw [Finset.sum_pair (by simp), Finset.sum_pair hne1'] at h
    refine ⟨?_, h.1 ▸ h.2.1⟩
    rw [← h.1, hxi, hPir, hVVP]
  -- the sign observables and their supports
  set X : Fin 2 → Matrix (Fin n) (Fin n) ℂ :=
    fun x => E (.inr x) (.inr (.inl 1)) - E (.inr x) (.inr (.inl (-1))) with hX
  set Y : Fin 2 → Matrix (Fin n) (Fin n) ℂ :=
    fun y => F (.inr y) (.inr (.inl 1)) - F (.inr y) (.inr (.inl (-1))) with hY
  have hXH : ∀ x, (X x)ᴴ = X x := fun x => by
    simp only [hX, Matrix.conjTranspose_sub, ((hE _).1 _).1.eq]
  have hYH : ∀ y, (Y y)ᴴ = Y y := fun y => by
    simp only [hY, Matrix.conjTranspose_sub, ((hF _).1 _).1.eq]
  have hsupA : ∀ x, X x * (E (.inr x) (.inr (.inl 1)) + E (.inr x) (.inr (.inl (-1)))) = X x :=
    fun x => by
    have h0 : E (.inr x) (.inr (.inl 1)) *
        (1 - (E (.inr x) (.inr (.inl 1)) + E (.inr x) (.inr (.inl (-1))))) = 0 :=
      le_proj_mul ((hE _).1 _) (by rw [add_sub_cancel_left]; exact (hE _).1 _) (hbrA x).2
    have h1 : E (.inr x) (.inr (.inl (-1))) *
        (1 - (E (.inr x) (.inr (.inl 1)) + E (.inr x) (.inr (.inl (-1))))) = 0 :=
      le_proj_mul ((hE _).1 _) (by rw [add_sub_cancel_right]; exact (hE _).1 _) (hbrA x).2
    have : X x * (1 - (E (.inr x) (.inr (.inl 1)) + E (.inr x) (.inr (.inl (-1))))) = 0 := by
      simp only [hX, Matrix.sub_mul, h0, h1, sub_zero]
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this
    exact this.symm
  have hsupB : ∀ y, Y y * (F (.inr y) (.inr (.inl 1)) + F (.inr y) (.inr (.inl (-1)))) = Y y :=
    fun y => by
    have h0 : F (.inr y) (.inr (.inl 1)) *
        (1 - (F (.inr y) (.inr (.inl 1)) + F (.inr y) (.inr (.inl (-1))))) = 0 :=
      le_proj_mul ((hF _).1 _) (by rw [add_sub_cancel_left]; exact (hF _).1 _) (hbrB y).2
    have h1 : F (.inr y) (.inr (.inl (-1))) *
        (1 - (F (.inr y) (.inr (.inl 1)) + F (.inr y) (.inr (.inl (-1))))) = 0 :=
      le_proj_mul ((hF _).1 _) (by rw [add_sub_cancel_right]; exact (hF _).1 _) (hbrB y).2
    have : Y y * (1 - (F (.inr y) (.inr (.inl 1)) + F (.inr y) (.inr (.inl (-1))))) = 0 := by
      simp only [hY, Matrix.sub_mul, h0, h1, sub_zero]
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this
    exact this.symm
  have hSAH : ∀ x, (Vf * Vfᴴ + Jc x * (Jc x)ᴴ)ᴴ = Vf * Vfᴴ + Jc x * (Jc x)ᴴ := fun x => by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hSBH : ∀ y, (Vf * Vfᴴ + Jr y * (Jr y)ᴴ)ᴴ = Vf * Vfᴴ + Jr y * (Jr y)ᴴ := fun y => by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hXS' : ∀ x, X x * (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) = X x := fun x => by
    rw [← (hbrA x).1]; exact hsupA x
  have hXS : ∀ x, (Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * X x = X x := fun x => by
    have := congrArg Matrix.conjTranspose (hXS' x)
    rwa [Matrix.conjTranspose_mul, hXH, hSAH] at this
  have hYS' : ∀ y, Y y * (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) = Y y := fun y => by
    rw [← (hbrB y).1]; exact hsupB y
  have hYS : ∀ y, (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) * Y y = Y y := fun y => by
    have := congrArg Matrix.conjTranspose (hYS' y)
    rwa [Matrix.conjTranspose_mul, hYH, hSBH] at this
  -- the frustrated sign table
  have hsg : ∀ x y (s t : ℤˣ), s * t ≠ sxy x y →
      E (.inr x) (.inr (.inl s)) * D * F (.inr y) (.inr (.inl t)) = 0 := by
    intro x y s t hst
    exact hl _ _ _ _ (by rw [V_sign]; simpa using hst)
  have hsgn : ∀ x y, (signC (sxy x y) = 1 ∧
      E (.inr x) (.inr (.inl 1)) * D * F (.inr y) (.inr (.inl (-1))) = 0 ∧
      E (.inr x) (.inr (.inl (-1))) * D * F (.inr y) (.inr (.inl 1)) = 0) ∨
      (signC (sxy x y) = -1 ∧
      E (.inr x) (.inr (.inl 1)) * D * F (.inr y) (.inr (.inl 1)) = 0 ∧
      E (.inr x) (.inr (.inl (-1))) * D * F (.inr y) (.inr (.inl (-1))) = 0) := by
    intro x y
    fin_cases x <;> fin_cases y
    · exact Or.inl ⟨by simp [sxy, signC], hsg _ _ _ _ (by decide), hsg _ _ _ _ (by decide)⟩
    · exact Or.inl ⟨by simp [sxy, signC], hsg _ _ _ _ (by decide), hsg _ _ _ _ (by decide)⟩
    · exact Or.inl ⟨by simp [sxy, signC], hsg _ _ _ _ (by decide), hsg _ _ _ _ (by decide)⟩
    · exact Or.inr ⟨by simp [sxy, signC], hsg _ _ _ _ (by decide), hsg _ _ _ _ (by decide)⟩
  have h49 : ∀ x y, X x * D * Y y = signC (sxy x y) •
      ((Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * D * (Vf * Vfᴴ + Jr y * (Jr y)ᴴ)) := fun x y => by
    rw [← (hbrA x).1, ← (hbrB y).1]
    exact (sign_alg _ _ _ _ D _ (hsgn x y)).1
  have h50 : ∀ x y, X x * D * (Vf * Vfᴴ + Jr y * (Jr y)ᴴ) = signC (sxy x y) •
      ((Vf * Vfᴴ + Jc x * (Jc x)ᴴ) * D * Y y) := fun x y => by
    rw [← (hbrA x).1, ← (hbrB y).1]
    exact (sign_alg _ _ _ _ D _ (hsgn x y)).2
  obtain ⟨U, V, hUU, hUU', hVV1, hVV2, hUDV, hUDfV, -, -⟩ :=
    bridge_core_c c hc D hDH Vf Df DK hDf hDK Jc Jr hVV hJcJc hJrJr hJcJr hVJc hVJr hDVf hDJc
      hDJr X Y hXH hYH hXS hXS' hYS hYS' h49 h50
  exact ⟨m, l, Wm, Vf, DK, Df, U, V, hWW, hVV, hWVf, hcomp, hUU, hUU', hVV1, hVV2, hDdec, hUDV,
    hUDfV, hDfH, hDKH⟩

end core17c


set_option maxHeartbeats 1000000 in
theorem t17 {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    (G : Game X Y A B) (hG : G.Valid) (FD : FlagData X Y A B) (c : ℝ) (hsuit : Suitable G FD c)
    (π' : X ⊕ Fin 2 → Y ⊕ Fin 2 → ℝ) (hπ' : (flagGame G FD π').Valid) (dA dB : ℕ)
    (S : Strategy (Fin dA) (Fin dB) (X ⊕ Fin 2) (Y ⊕ Fin 2) (Option A ⊕ (ℤˣ ⊕ B))
      (Option B ⊕ (ℤˣ ⊕ A)))
    (hS : winProb (flagGame G FD π') S = 1) :
    StateSelfTest S (psiC FD.d c) := by
  classical
  obtain ⟨hc0, hc1, hPproj, hQproj, hwin0, hST, hQw, hPv, hwunit, hvunit, hwv⟩ := hsuit
  have hQH : ∀ y b, (FD.Q y b)ᴴ = FD.Q y b := fun y b => ((hQproj y).1.1 b).1.eq
  have hunit_dot : ∀ v : Fin FD.d → ℂ, IsUnitVec v → star v ⬝ᵥ v = 1 := by
    intro v hv
    unfold IsUnitVec at hv
    simp only [dotProduct, Pi.star_apply]
    have : ∀ k, star (v k) * v k = ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
      intro k; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [this]
    rw [← Complex.ofReal_sum, hv, Complex.ofReal_one]
  have hwu : ∀ x, star (FD.w x) ⬝ᵥ FD.w x = 1 := fun x => hunit_dot _ (hwunit x)
  have hvu : ∀ y, star (FD.v y) ⬝ᵥ FD.v y = 1 := fun y => hunit_dot _ (hvunit y)
  have hd : 0 < FD.d := by
    rcases Nat.eq_zero_or_pos FD.d with h | h
    · exfalso
      have := hwu 0
      have e : star (FD.w 0) ⬝ᵥ FD.w 0 = 0 := by
        simp only [dotProduct]
        exact Finset.sum_eq_zero fun k _ => absurd k.isLt (by omega)
      rw [e] at this; exact zero_ne_one this
    · exact h
  obtain ⟨r, VA, VB, σ, hVA, hVB, hσpos, hΨ, hσsum, hsuppA, hsuppB⟩ := schmidt S.ψ S.ψ_unit
  set D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun k => (σ k : ℂ)) with hDdef
  have hD : D.PosDef := Matrix.posDef_diagonal_iff.mpr fun k => by
    exact_mod_cast hσpos k
  have hDH : Dᴴ = D := hD.1.eq
  have hVBt : VBᵀ * (VBᵀ)ᴴ = 1 := by
    have h := congrArg Matrix.transpose hVB
    rw [Matrix.transpose_mul, Matrix.transpose_one] at h
    rw [← h]; congr 1
  set Et : X ⊕ Fin 2 → Option A ⊕ (ℤˣ ⊕ B) → Matrix (Fin r) (Fin r) ℂ :=
    fun q a => VAᴴ * S.E q a * VA with hEtdef
  set Ft : Y ⊕ Fin 2 → Option B ⊕ (ℤˣ ⊕ A) → Matrix (Fin r) (Fin r) ℂ :=
    fun q b => VBᵀ * (S.F q b)ᵀ * (VBᵀ)ᴴ with hFtdef
  have hEt : ∀ q, IsPOVM (Et q) := fun q =>
    ⟨fun a => ((S.E_povm q).1 a).conjTranspose_mul_mul_same VA, by
      simp only [Et]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, (S.E_povm q).2, Matrix.mul_one, hVA]⟩
  have hFt : ∀ q, IsPOVM (Ft q) := fun q =>
    ⟨fun b => by
      have := ((S.F_povm q).1 b).transpose.conjTranspose_mul_mul_same ((VBᵀ)ᴴ)
      rwa [Matrix.conjTranspose_conjTranspose] at this, by
      simp only [Ft]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.transpose_sum, (S.F_povm q).2,
        Matrix.transpose_one, Matrix.mul_one, hVBt]⟩
  have hl : ∀ q r' a b, (flagGame G FD π').V q r' a b = false → Et q a * D * Ft r' b = 0 := by
    intro q r' a b hv
    have h0 := perfect_zero_gen (flagGame G FD π') hπ' S hS q r' a b hv
    rw [corr_compress S.ψ VA VB D hDH hΨ] at h0
    exact zero_of_trace ((hEt q).1 a) ((hFt r').1 b) hDH h0
  obtain ⟨m, l, Wm, Vf, DK, Df, U, V, hWW, hVV, hWVf, hcomp, hUU, hUU', hVV1, hVV2, hDdec, hUDV,
    hUDfV, hDfH, hDKH⟩ := core_pre17 hD hEt hFt hl c hc0 hG hST hQH hd hQw hPv hwu hvu hwv
  set W := stk Vfᴴ (((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ Uᴴ) * Wm) with hWdef
  set W' := stk Vfᴴ (((1 : Matrix (Fin FD.d) (Fin FD.d) ℂ) ⊗ₖ Vᴴ) * Wm) with hW'def
  obtain ⟨hW1, hW2⟩ := stk_unitary hWW hVV hWVf hUU hUU' hcomp
  obtain ⟨hW'1, hW'2⟩ := stk_unitary hWW hVV hWVf hVV1 hVV2 hcomp
  have hconjmul : ∀ {κ ι ν : Type} [Fintype ι] (A : Matrix κ ι ℂ) (B : Matrix ι ν ℂ),
      A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) = (A * B).map (starRingEnd ℂ) :=
    fun A B => (Matrix.map_mul).symm
  have hcne : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hsq : 0 < c ^ 2 + (FD.d : ℝ) := by positivity
  set κc : ℝ := Real.sqrt (c ^ 2 + FD.d) / c with hκc
  refine ⟨l, W * VAᴴ, W'.map (starRingEnd ℂ) * VBᴴ, fun p => (κc : ℂ) * Df p.1 p.2,
    ?_, ?_, ?_, ?_⟩
  · -- the auxiliary state is a unit vector
    unfold IsUnitVec
    have htr : (D * D).trace = 1 := by
      rw [hDdef, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      have : ((∑ k, σ k ^ 2 : ℝ) : ℂ) = 1 := by rw [hσsum]; simp
      rw [← this]; push_cast; simp [sq]
    have h9 := trace_Dc c hc0 hWW hVV hWVf hUU hVV1 hDfH hDKH hUDfV
    rw [← hDdec, htr] at h9
    have hre := congrArg Complex.re h9
    simp only [Complex.one_re] at hre
    have hfac : (1 + (Fintype.card (Fin FD.d) : ℂ) / ((c : ℂ) * (c : ℂ))) =
        (((c ^ 2 + FD.d) / c ^ 2 : ℝ) : ℂ) := by
      simp only [Fintype.card_fin]; push_cast; field_simp
    rw [hfac, Complex.re_ofReal_mul] at hre
    calc ∑ p : Fin l × Fin l, ‖(κc : ℂ) * Df p.1 p.2‖ ^ 2
        = κc ^ 2 * ∑ p : Fin l × Fin l, ‖Df p.1 p.2‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ = κc ^ 2 * (Df * Dfᴴ).trace.re := by rw [trace_normSq]
      _ = 1 := by
          rw [hDfH, hκc, div_pow, Real.sq_sqrt hsq.le]
          rw [← hre]
  · refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc W * VAᴴ * (VA * Wᴴ) = W * (VAᴴ * VA) * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hVA, Matrix.mul_one, hW1]
    · have e : (W * VAᴴ)ᴴ * (W * VAᴴ) = VA * VAᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc VA * Wᴴ * (W * VAᴴ) = VA * (Wᴴ * W) * VAᴴ := by simp only [Matrix.mul_assoc]
          _ = VA * VAᴴ := by rw [hW2, Matrix.mul_one]
      rw [e]; exact hsuppA
  · refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, map_conj_ct]
      calc W'.map (starRingEnd ℂ) * VBᴴ * (VB * (W'ᴴ).map (starRingEnd ℂ))
          = W'.map (starRingEnd ℂ) * (VBᴴ * VB) * (W'ᴴ).map (starRingEnd ℂ) := by
            simp only [Matrix.mul_assoc]
        _ = (W' * W'ᴴ).map (starRingEnd ℂ) := by rw [hVB, Matrix.mul_one, hconjmul]
        _ = 1 := by rw [hW'1]; exact Matrix.map_one _ (by simp) (by simp)
    · have e : (W'.map (starRingEnd ℂ) * VBᴴ)ᴴ * (W'.map (starRingEnd ℂ) * VBᴴ) = VB * VBᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, map_conj_ct]
        calc VB * (W'ᴴ).map (starRingEnd ℂ) * (W'.map (starRingEnd ℂ) * VBᴴ)
            = VB * ((W'ᴴ).map (starRingEnd ℂ) * W'.map (starRingEnd ℂ)) * VBᴴ := by
              simp only [Matrix.mul_assoc]
          _ = VB * VBᴴ := by
              rw [hconjmul, hW'2, Matrix.map_one _ (by simp) (by simp), Matrix.mul_one]
      rw [e]; exact hsuppB
  · intro h k h' k'
    rw [kron_mulVec]
    have hVBt' : VBᵀ * VBᴴᵀ = 1 := hVBt
    have e : W * VAᴴ * coeffMat S.ψ * (W'.map (starRingEnd ℂ) * VBᴴ)ᵀ = W * D * W'ᴴ := by
      rw [hΨ, Matrix.transpose_mul, map_conj_tr]
      calc W * VAᴴ * (VA * D * VBᵀ) * (VBᴴᵀ * W'ᴴ)
          = W * (VAᴴ * VA) * D * (VBᵀ * VBᴴᵀ) * W'ᴴ := by simp only [Matrix.mul_assoc]
        _ = W * D * W'ᴴ := by rw [hVA, hVBt', Matrix.mul_one, Matrix.mul_one]
    rw [e, hDdec, state_blk hWW hVV hWVf hUU hVV1, hUDV]
    have hsqne : (Real.sqrt (c ^ 2 + FD.d) : ℂ) ≠ 0 := by
      have := Real.sqrt_pos.mpr hsq
      exact_mod_cast this.ne'
    cases h with
    | none =>
      cases h' with
      | none =>
        simp only [blk, psiC, Matrix.of_apply, Option.elim, hκc]
        push_cast
        field_simp
      | some z' => simp [blk, psiC]
    | some z =>
      cases h' with
      | none => simp [blk, psiC]
      | some z' =>
        simp only [blk, psiC, Matrix.of_apply, Option.elim, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, hκc]
        split_ifs
        · push_cast; field_simp
        · simp

end W56F
end RightEntanglement

open RightEntanglement

theorem solution {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    (G : Game X Y A B) (hG : G.Valid) (D : FlagData X Y A B) (c : ℝ) (hsuit : Suitable G D c)
    (π' : X ⊕ Fin 2 → Y ⊕ Fin 2 → ℝ) (hπ' : (flagGame G D π').Valid) (dA dB : ℕ)
    (S : Strategy (Fin dA) (Fin dB) (X ⊕ Fin 2) (Y ⊕ Fin 2) (Option A ⊕ (ℤˣ ⊕ B))
      (Option B ⊕ (ℤˣ ⊕ A)))
    (hS : winProb (flagGame G D π') S = 1) :
    StateSelfTest S (psiC D.d c) :=
  W56F.t17 G hG D c hsuit π' hπ' dA dB S hS
