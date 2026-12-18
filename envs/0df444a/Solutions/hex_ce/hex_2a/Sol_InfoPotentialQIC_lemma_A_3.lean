-- Prove2me | solution 1 for InfoPotentialQIC.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:50:49.088819+00:00
-- url     : https://prove2.me/submissions/885268fd-3515-467b-93d2-556acd537106

import Mathlib
import Definitions.hex_3f.hex_8e.Def_InfoPotentialQIC_Reduced

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC.AuxA3

open InfoPotentialQIC Polynomial

/-- The indicator of the nonzero reals, whose functional calculus is the support projection. -/
noncomputable def sF : ℝ → ℝ := fun x => if x = 0 then 0 else 1

theorem suppProj_def {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ) :
    suppProj σ = cfc sF σ := rfl

theorem contOn {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ σ) :=
  (Matrix.finite_real_spectrum (A := σ)).continuousOn f

/-- Properties of the support projection of a Hermitian matrix. -/
theorem suppProj_props {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ)
    (hσ : σ.IsHermitian) :
    (suppProj σ)ᴴ = suppProj σ ∧ suppProj σ * suppProj σ = suppProj σ ∧
      (∃ G : Matrix ι ι ℂ, suppProj σ = σ * G) ∧ suppProj σ * σ = σ := by
  have hsa : IsSelfAdjoint σ := hσ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := cfc_predicate sF σ
    exact h
  · rw [suppProj_def, ← cfc_mul sF sF σ (contOn σ _) (contOn σ _)]
    apply cfc_congr
    intro x _
    simp only [sF]
    split_ifs <;> simp
  · refine ⟨cfc (fun x : ℝ => if x = 0 then 0 else x⁻¹) σ, ?_⟩
    have hmul := cfc_mul (fun x : ℝ => x) (fun x : ℝ => if x = 0 then 0 else x⁻¹) σ
      (contOn σ _) (contOn σ _)
    rw [cfc_id' ℝ σ] at hmul
    rw [suppProj_def, ← hmul]
    apply cfc_congr
    intro x _
    simp only [sF]
    split_ifs with h
    · simp [h]
    · field_simp
  · have hmul := cfc_mul sF (fun x : ℝ => x) σ (contOn σ _) (contOn σ _)
    rw [cfc_id' ℝ σ] at hmul
    rw [suppProj_def, ← hmul]
    conv_rhs => rw [← cfc_id' ℝ σ]
    apply cfc_congr
    intro x _
    simp only [sF]
    split_ifs with h
    · simp [h]
    · simp

/-- Intertwining of polynomial calculus with an isometric conjugation. -/
theorem aeval_intertwine {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) (σ : Matrix ι ι ℂ) (q : ℝ[X]) :
    aeval (V * σ * Vᴴ) q * V = V * aeval σ q := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  | add p q hp hq =>
    rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial n a h =>
    have e1 : (C a * X ^ (n + 1) : ℝ[X]) = C a * X ^ n * X := by ring
    have hL : aeval (V * σ * Vᴴ) (C a * X ^ n * X) =
        aeval (V * σ * Vᴴ) (C a * X ^ n) * (V * σ * Vᴴ) := by
      rw [map_mul, aeval_X]
    have hR : aeval σ (C a * X ^ n * X) = aeval σ (C a * X ^ n) * σ := by
      rw [map_mul, aeval_X]
    rw [e1, hL, hR]
    calc aeval (V * σ * Vᴴ) (C a * X ^ n) * (V * σ * Vᴴ) * V
        = aeval (V * σ * Vᴴ) (C a * X ^ n) * V * σ * (Vᴴ * V) := by
          simp only [Matrix.mul_assoc]
      _ = V * aeval σ (C a * X ^ n) * σ := by rw [hV, Matrix.mul_one, h]
      _ = V * (aeval σ (C a * X ^ n) * σ) := by rw [Matrix.mul_assoc]

/-- The functional calculus (with `f 0 = 0`) commutes with an isometric conjugation. -/
theorem cfc_conj_isometry {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) (σ : Matrix ι ι ℂ) (hσ : σ.IsHermitian)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    cfc f (V * σ * Vᴴ) = V * cfc f σ * Vᴴ := by
  classical
  have hsa : IsSelfAdjoint σ := hσ
  have hsa' : IsSelfAdjoint (V * σ * Vᴴ) := by
    show (V * σ * Vᴴ)ᴴ = V * σ * Vᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hσ.eq, Matrix.mul_assoc]
  set S : Finset ℝ := ((Matrix.finite_real_spectrum (A := σ)).union
    ((Matrix.finite_real_spectrum (A := V * σ * Vᴴ)).union (Set.finite_singleton 0))).toFinset
    with hS
  set p : ℝ[X] := Lagrange.interpolate S id f with hp
  have hpS : ∀ x ∈ S, p.eval x = f x := by
    intro x hx
    have := Lagrange.eval_interpolate_at_node (s := S) (v := id) f
      (Set.injOn_id _) hx
    exact this
  have h0S : (0 : ℝ) ∈ S := by simp [hS]
  have h1 : cfc f σ = aeval σ p := by
    rw [← cfc_polynomial p σ]
    apply cfc_congr
    intro x hx
    exact (hpS x (by simp [hS, hx])).symm
  have h2 : cfc f (V * σ * Vᴴ) = aeval (V * σ * Vᴴ) p := by
    rw [← cfc_polynomial p (V * σ * Vᴴ)]
    apply cfc_congr
    intro x hx
    exact (hpS x (by simp [hS, hx])).symm
  have hp0 : p.eval 0 = 0 := by rw [hpS 0 h0S, hf]
  obtain ⟨q, hq⟩ : X ∣ p := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    exact hp0
  rw [h1, h2, hq, mul_comm, map_mul, map_mul, aeval_X, aeval_X]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, aeval_intertwine V hV σ q]
  simp only [Matrix.mul_assoc]

/-- The homogeneous equation has only the trivial solution on `supp σ`. -/
theorem homog_zero {ι : Type} [Fintype ι] [DecidableEq ι] (u : ℝ) (hu : 0 < u)
    (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (N : Matrix ι ι ℂ)
    (hNP : N = suppProj σ * N * suppProj σ)
    (hE : suppProj σ * (ρ * N + (u : ℂ) • (N * σ)) * suppProj σ = 0) : N = 0 := by
  obtain ⟨hPh, hPP, ⟨G, hPG⟩, hPσ⟩ := suppProj_props σ hσ.1
  set P := suppProj σ with hP
  have hNH : Nᴴ = P * Nᴴ * P := by
    conv_lhs => rw [hNP]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc]
  have htr : (Nᴴ * ρ * N).trace + (u : ℂ) * (N * σ * Nᴴ).trace = 0 := by
    have e1 : (Nᴴ * (P * (ρ * N + (u : ℂ) • (N * σ)) * P)).trace =
        (Nᴴ * (ρ * N + (u : ℂ) • (N * σ))).trace := by
      rw [show Nᴴ * (P * (ρ * N + (u : ℂ) • (N * σ)) * P) =
          (Nᴴ * P * (ρ * N + (u : ℂ) • (N * σ))) * P by simp only [Matrix.mul_assoc]]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hNH]
    rw [hE, Matrix.mul_zero, Matrix.trace_zero] at e1
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at e1
    have e2 : (Nᴴ * (N * σ)).trace = (N * σ * Nᴴ).trace := Matrix.trace_mul_comm _ _
    rw [e2, ← Matrix.mul_assoc] at e1
    exact e1.symm
  have hA1 : 0 ≤ (Nᴴ * ρ * N).trace := (hρ.conjTranspose_mul_mul_same N).trace_nonneg
  have hA2 : 0 ≤ (N * σ * Nᴴ).trace := (hσ.mul_mul_conjTranspose_same N).trace_nonneg
  have hT2 : (N * σ * Nᴴ).trace = 0 := by
    have r1 := congrArg Complex.re htr
    have i2 := (Complex.nonneg_iff.mp hA2).2
    have r1' := (Complex.nonneg_iff.mp hA1).1
    have r2' := (Complex.nonneg_iff.mp hA2).1
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re] at r1
    apply Complex.ext
    · simp only [Complex.zero_re]
      nlinarith
    · simp only [Complex.zero_im]
      exact i2.symm
  have hNσN : N * σ * Nᴴ = 0 := ((hσ.mul_mul_conjTranspose_same N).trace_eq_zero_iff).mp hT2
  have hσN : σ * Nᴴ = 0 := by
    have hv : ∀ x : ι → ℂ, σ *ᵥ (Nᴴ *ᵥ x) = 0 := by
      intro x
      apply (hσ.dotProduct_mulVec_zero_iff (Nᴴ *ᵥ x)).mp
      have : star x ⬝ᵥ (N * σ * Nᴴ) *ᵥ x = 0 := by rw [hNσN, Matrix.zero_mulVec, dotProduct_zero]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec] at this
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      exact this
    ext i j
    have := congrFun (hv (Pi.single j 1)) i
    rw [Matrix.mulVec_mulVec] at this
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hNσ : N * σ = 0 := by
    have := congrArg Matrix.conjTranspose hσN
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hσ.1.eq,
      Matrix.conjTranspose_zero] at this
    exact this
  rw [hNP, Matrix.mul_assoc, hPG, ← Matrix.mul_assoc N σ G, hNσ, Matrix.zero_mul,
    Matrix.mul_zero]

/-- Uniqueness of the solution of eq. (1) on `supp σ`. -/
theorem fuSolution_unique {ι : Type} [Fintype ι] [DecidableEq ι] (u : ℝ) (hu : 0 < u)
    (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (M₁ M₂ : Matrix ι ι ℂ)
    (h₁ : IsFuSolution u ρ σ M₁) (h₂ : IsFuSolution u ρ σ M₂) : M₁ = M₂ := by
  have h := homog_zero u hu ρ σ hρ hσ (M₁ - M₂) (by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← h₁.1, ← h₂.1]) (by
      have e : suppProj σ * (ρ * (M₁ - M₂) + (u : ℂ) • ((M₁ - M₂) * σ)) * suppProj σ =
          suppProj σ * (ρ * M₁ + (u : ℂ) • (M₁ * σ)) * suppProj σ -
            suppProj σ * (ρ * M₂ + (u : ℂ) • (M₂ * σ)) * suppProj σ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_add, Matrix.add_mul]
        abel
      rw [e, h₁.2, h₂.2, sub_self])
  exact sub_eq_zero.mp h

/-- Existence of the solution of eq. (1) on `supp σ` (finite dimension: injective implies
surjective). -/
theorem fuSolution_exists {ι : Type} [Fintype ι] [DecidableEq ι] (u : ℝ) (hu : 0 < u)
    (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ∃ M, IsFuSolution u ρ σ M := by
  obtain ⟨hPh, hPP, ⟨G, hPG⟩, hPσ⟩ := suppProj_props σ hσ.1
  set P := suppProj σ with hP
  let Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun M => P * (ρ * (P * M * P) + (u : ℂ) • ((P * M * P) * σ)) * P + (M - P * M * P)
      map_add' := fun A B => by
        simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
        abel
      map_smul' := fun c A => by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          RingHom.id_apply]
        module }
  have hPXP : ∀ X : Matrix ι ι ℂ, P * (P * X * P) * P = P * X * P := by
    intro X
    calc P * (P * X * P) * P = (P * P) * X * (P * P) := by simp only [Matrix.mul_assoc]
      _ = P * X * P := by rw [hPP]
  have hproj : ∀ M, P * Φ M * P = P * (ρ * (P * M * P) + (u : ℂ) • ((P * M * P) * σ)) * P := by
    intro M
    show P * (P * (ρ * (P * M * P) + (u : ℂ) • ((P * M * P) * σ)) * P + (M - P * M * P)) * P = _
    rw [Matrix.mul_add, Matrix.add_mul, hPXP, Matrix.mul_sub, Matrix.sub_mul, hPXP, sub_self,
      add_zero]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro M hM
    have h1 := hproj M
    rw [hM, Matrix.mul_zero, Matrix.zero_mul] at h1
    have hN : P * M * P = 0 := by
      apply homog_zero u hu ρ σ hρ hσ (P * M * P) (hPXP M).symm h1.symm
    have h2 : M - P * M * P = 0 := by
      have : Φ M = P * (ρ * (P * M * P) + (u : ℂ) • ((P * M * P) * σ)) * P + (M - P * M * P) :=
        rfl
      rw [hM, ← h1, zero_add] at this
      exact this.symm
    rw [hN, sub_zero] at h2
    exact h2
  have hsurj : Function.Surjective Φ := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨M, hM⟩ := hsurj (P * (ρ - σ) * P)
  have h1 := hproj M
  rw [hM, hPXP] at h1
  have h2 : M = P * M * P := by
    have : Φ M = P * (ρ * (P * M * P) + (u : ℂ) • ((P * M * P) * σ)) * P + (M - P * M * P) := rfl
    rw [hM, ← h1] at this
    have h3 : M - P * M * P = 0 := by
      have := congrArg (fun X => X - P * (ρ - σ) * P) this
      simp only [sub_self, add_sub_cancel_left] at this
      exact this.symm
    exact (sub_eq_zero.mp h3)
  refine ⟨M, h2, ?_⟩
  rw [← h2] at h1
  exact h1.symm

/-- Characterization of the support projection. -/
theorem suppProj_eq_of {ι : Type} [Fintype ι] [DecidableEq ι] (σ Q : Matrix ι ι ℂ)
    (hσ : σ.IsHermitian) (hQh : Qᴴ = Q) (hQσ : Q * σ = σ) (hQG : ∃ G' : Matrix ι ι ℂ, Q = σ * G') :
    suppProj σ = Q := by
  obtain ⟨hPh, hPP, ⟨G, hPG⟩, hPσ⟩ := suppProj_props σ hσ
  obtain ⟨G', hG'⟩ := hQG
  have h1 : suppProj σ = Q * suppProj σ := by
    calc suppProj σ = σ * G := hPG
      _ = (Q * σ) * G := by rw [hQσ]
      _ = Q * (σ * G) := Matrix.mul_assoc _ _ _
      _ = Q * suppProj σ := by rw [← hPG]
  have h2 : Q = suppProj σ * Q := by
    calc Q = σ * G' := hG'
      _ = (suppProj σ * σ) * G' := by rw [hPσ]
      _ = suppProj σ * (σ * G') := Matrix.mul_assoc _ _ _
      _ = suppProj σ * Q := by rw [← hG']
  have h3 := congrArg Matrix.conjTranspose h1
  rw [Matrix.conjTranspose_mul, hPh, hQh] at h3
  rw [h3, ← h2]

theorem trace_submatrix_equiv {Q R : Type} [Fintype Q] [Fintype R] (e : Q ≃ R)
    (A : Matrix R R ℂ) : (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun j => A j j)

/-- Cayley–Hamilton type identities for a `2 × 2` matrix of trace one. -/
theorem fin_two_identities (B : Matrix (Fin 2) (Fin 2) ℂ) (htr : B.trace = 1) (u : ℂ) :
    B * (1 - B) = B.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (1 + u • B).trace = 2 + u ∧ (1 + u • B).det = 1 + u + u ^ 2 * B.det ∧
      ((1 + u • B)⁻¹).trace = (1 + u • B).trace / (1 + u • B).det := by
  rw [Matrix.trace_fin_two] at htr
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.one_apply]
      linear_combination (-B 0 0) * htr
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.one_apply]
      linear_combination (-B 0 1) * htr
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.one_apply]
      linear_combination (-B 1 0) * htr
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.one_apply]
      linear_combination (-B 1 1) * htr
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_fin_two, htr]
    simp
  · rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp [Matrix.one_apply]
    linear_combination u * htr
  · rw [Matrix.inv_def, Matrix.trace_smul, Matrix.adjugate_fin_two, Matrix.trace_fin_two_of,
      Matrix.trace_fin_two, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]
    ring

theorem qubit_part {Q : Type} [Fintype Q] [DecidableEq Q] (hQ : Fintype.card Q = 2)
    (B : Matrix Q Q ℂ) (hBpsd : B.PosSemidef) (htr : B.trace = 1) (u : ℝ) (hu : 0 < u) :
    (u + 1) / u * (Matrix.trace (B * (1 - B) * (1 + (u : ℂ) • B)⁻¹)).re = phiU u (B.det).re := by
  set e : Q ≃ Fin 2 := Fintype.equivFinOfCardEq hQ with he
  set B' : Matrix (Fin 2) (Fin 2) ℂ := B.submatrix e.symm e.symm with hB'
  have hBB : B = B'.submatrix e e := by
    ext i j
    simp [hB']
  have htr' : B'.trace = 1 := by rw [hB', trace_submatrix_equiv]; exact htr
  obtain ⟨h1, h2, h3, h4⟩ := fin_two_identities B' htr' (u : ℂ)
  have hdet : B.det = B'.det := by rw [hBB, Matrix.det_submatrix_equiv_self]
  have hone : (1 : Matrix Q Q ℂ) = (1 : Matrix (Fin 2) (Fin 2) ℂ).submatrix e e :=
    (Matrix.submatrix_one_equiv e).symm
  have hsub1 : (1 : Matrix Q Q ℂ) - B'.submatrix e e = (1 - B').submatrix e e := by
    ext i j
    simp [Matrix.one_apply]
  have hadd1 : (1 : Matrix Q Q ℂ) + (u : ℂ) • B'.submatrix e e =
      (1 + (u : ℂ) • B').submatrix e e := by
    ext i j
    simp [Matrix.one_apply]
  have hB1 : B * (1 - B) = B.det • (1 : Matrix Q Q ℂ) := by
    rw [hdet, hBB, hsub1, Matrix.submatrix_mul_equiv, h1]
    ext i j
    simp [Matrix.one_apply]
  have hA : (1 + (u : ℂ) • B)⁻¹ = ((1 + (u : ℂ) • B')⁻¹).submatrix e e := by
    rw [hBB, hadd1, Matrix.inv_submatrix_equiv]
  have htrA : ((1 + (u : ℂ) • B)⁻¹).trace = (2 + (u : ℂ)) / (1 + u + u ^ 2 * B.det) := by
    rw [hA, trace_submatrix_equiv, h4, h2, h3, hdet]
  -- the determinant is real and nonnegative
  set d := (B.det).re with hd
  have him : (B.det).im = 0 := by
    have h := Matrix.det_conjTranspose B
    rw [hBpsd.1.eq] at h
    have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hdetC : B.det = (d : ℂ) := by
    apply Complex.ext
    · simp [hd]
    · simp [him]
  have hd0 : 0 ≤ d := by
    have := hBpsd.det_nonneg
    rw [hdetC] at this
    exact_mod_cast this
  rw [hB1, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, htrA, smul_eq_mul, hdetC]
  have hden : (0 : ℝ) < 1 + u + u ^ 2 * d := by positivity
  have hcast : (d : ℂ) * ((2 + (u : ℂ)) / (1 + u + u ^ 2 * (d : ℂ))) =
      ((d * (2 + u) / (1 + u + u ^ 2 * d) : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [hcast, Complex.ofReal_re]
  unfold phiU
  field_simp
  ring

/-- Block-diagonal matrices on `X × Q` (block index first). -/
noncomputable def bd {X Q : Type} [DecidableEq X] (A : X → Matrix Q Q ℂ) :
    Matrix (X × Q) (X × Q) ℂ :=
  Matrix.of fun p p' => if p.1 = p'.1 then A p.1 p.2 p'.2 else 0

section BD

variable {X Q : Type} [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q]

theorem bd_mul (A B : X → Matrix Q Q ℂ) : bd A * bd B = bd (fun x => A x * B x) := by
  ext ⟨x, q⟩ ⟨x', q'⟩
  simp only [bd, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    mul_ite, mul_zero]
  by_cases h : x = x'
  · subst h
    simp
  · simp only [h, if_false]
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro r _
    by_cases h1 : x = y
    · subst h1
      simp [h]
    · simp [h1]

theorem bd_add (A B : X → Matrix Q Q ℂ) : bd A + bd B = bd (fun x => A x + B x) := by
  ext ⟨x, q⟩ ⟨x', q'⟩
  simp only [bd, Matrix.add_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem bd_sub (A B : X → Matrix Q Q ℂ) : bd A - bd B = bd (fun x => A x - B x) := by
  ext ⟨x, q⟩ ⟨x', q'⟩
  simp only [bd, Matrix.sub_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem bd_smul (c : ℂ) (A : X → Matrix Q Q ℂ) : c • bd A = bd (fun x => c • A x) := by
  ext ⟨x, q⟩ ⟨x', q'⟩
  simp only [bd, Matrix.smul_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem bd_conjTranspose (A : X → Matrix Q Q ℂ) : (bd A)ᴴ = bd (fun x => (A x)ᴴ) := by
  ext ⟨x, q⟩ ⟨x', q'⟩
  simp only [bd, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : x = x'
  · subst h; simp
  · simp [h, Ne.symm h]

theorem trace_bd (A : X → Matrix Q Q ℂ) : (bd A).trace = ∑ x, (A x).trace := by
  simp only [Matrix.trace, Matrix.diag, bd, Matrix.of_apply, Fintype.sum_prod_type, if_true]

theorem bd_ext (A B : X → Matrix Q Q ℂ) (h : ∀ x, A x = B x) : bd A = bd B := by
  rw [show A = B from funext h]

end BD

theorem pureDM_eq {Q : Type} [Fintype Q] (ψ : Q → ℂ) :
    pureDM ψ = Matrix.vecMulVec ψ (star ψ) := by
  ext i j
  simp [pureDM, Matrix.vecMulVec_apply]

theorem pureDM_sq {Q : Type} [Fintype Q] (ψ : Q → ℂ) (hψ : IsUnitVec ψ) :
    pureDM ψ * pureDM ψ = pureDM ψ := by
  have h1 : ∑ k, star (ψ k) * ψ k = 1 := by
    have := hψ
    unfold IsUnitVec at this
    have e : ∀ k, star (ψ k) * ψ k = ((‖ψ k‖ ^ 2 : ℝ) : ℂ) := by
      intro k
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      ring
    simp only [e]
    exact_mod_cast this
  ext i j
  simp only [pureDM, Matrix.mul_apply]
  calc ∑ k, ψ i * (starRingEnd ℂ) (ψ k) * (ψ k * (starRingEnd ℂ) (ψ j))
      = ψ i * (starRingEnd ℂ) (ψ j) * ∑ k, star (ψ k) * ψ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [Complex.star_def]
        ring
    _ = ψ i * (starRingEnd ℂ) (ψ j) := by rw [h1, mul_one]

theorem trace_pureDM {Q : Type} [Fintype Q] (ψ : Q → ℂ) (hψ : IsUnitVec ψ) :
    (pureDM ψ).trace = 1 := by
  unfold IsUnitVec at hψ
  simp only [Matrix.trace, Matrix.diag, pureDM]
  have e : ∀ k, ψ k * (starRingEnd ℂ) (ψ k) = ((‖ψ k‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    rw [Complex.mul_conj']
    push_cast
    ring
  simp only [e]
  exact_mod_cast hψ

/-- From `N σ N† = 0` with `σ ≥ 0` deduce `σ N† = 0`. -/
theorem mul_conjTranspose_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] (σ N : Matrix ι ι ℂ)
    (hσ : σ.PosSemidef) (hNσN : N * σ * Nᴴ = 0) : σ * Nᴴ = 0 := by
  have hv : ∀ x : ι → ℂ, σ *ᵥ (Nᴴ *ᵥ x) = 0 := by
    intro x
    apply (hσ.dotProduct_mulVec_zero_iff (Nᴴ *ᵥ x)).mp
    have : star x ⬝ᵥ (N * σ * Nᴴ) *ᵥ x = 0 := by rw [hNσN, Matrix.zero_mulVec, dotProduct_zero]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec] at this
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    exact this
  ext i j
  have := congrFun (hv (Pi.single j 1)) i
  rw [Matrix.mulVec_mulVec] at this
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

/-- Part 1 of Lemma A.3: the closed form of `F_u` for pure conditional states. -/
theorem part1_A3 {X Q : Type} [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q]
    (w : X → ℝ) (hw : IsDist w) (v : X → Q → ℂ) (hv : ∀ x, IsUnitVec (v x)) (u : ℝ)
    (hu : 0 < u) :
    Fu u (cqState w (fun x => pureDM (v x)))
        (Matrix.diagonal (fun x => (w x : ℂ)) ⊗ₖ ∑ x, (w x : ℂ) • pureDM (v x)) =
      (u + 1) / u * (Matrix.trace ((∑ x, (w x : ℂ) • pureDM (v x)) *
        (1 - ∑ x, (w x : ℂ) • pureDM (v x)) *
        (1 + (u : ℂ) • ∑ x, (w x : ℂ) • pureDM (v x))⁻¹)).re := by
  set ρb : Matrix Q Q ℂ := ∑ x, (w x : ℂ) • pureDM (v x) with hρb
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hw0 : ∀ x, (0 : ℂ) ≤ (w x : ℂ) := fun x => Complex.zero_le_real.mpr (hw.1 x)
  have hPpsd : ∀ x, (pureDM (v x)).PosSemidef := fun x => by
    rw [pureDM_eq]; exact Matrix.posSemidef_vecMulVec_self_star _
  have hPh : ∀ x, (pureDM (v x))ᴴ = pureDM (v x) := fun x => (hPpsd x).1.eq
  have hPP : ∀ x, pureDM (v x) * pureDM (v x) = pureDM (v x) := fun x => pureDM_sq _ (hv x)
  have hρbpsd : ρb.PosSemidef :=
    Matrix.posSemidef_sum _ (fun x _ => (hPpsd x).smul (hw0 x))
  have hρbh : ρbᴴ = ρb := hρbpsd.1.eq
  have htrρb : ρb.trace = 1 := by
    rw [hρb, Matrix.trace_sum]
    simp only [Matrix.trace_smul, trace_pureDM _ (hv _), smul_eq_mul, mul_one]
    exact_mod_cast hw.2
  -- the resolvent
  set A : Matrix Q Q ℂ := 1 + (u : ℂ) • ρb with hA
  have hApd : A.PosDef :=
    Matrix.PosDef.one.add_posSemidef (hρbpsd.smul (Complex.zero_le_real.mpr hu.le))
  have hAunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hApd.isUnit
  set R : Matrix Q Q ℂ := A⁻¹ with hR
  have hRA : R * A = 1 := Matrix.nonsing_inv_mul A hAunit
  have hAR : A * R = 1 := Matrix.mul_nonsing_inv A hAunit
  -- the support projection of `ρb`
  obtain ⟨hPph, hPpPp, ⟨GPp, hPpG⟩, hPpρ⟩ := suppProj_props ρb hρbpsd.1
  set Pp := suppProj ρb with hPp
  have hρPp : ρb * Pp = ρb := by
    have := congrArg Matrix.conjTranspose hPpρ
    rw [Matrix.conjTranspose_mul, hρbh, hPph] at this
    exact this
  have hPpA : Pp * A = A * Pp := by
    rw [hA, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, hPpρ, hρPp]
  have hPpR : Pp * R = R * Pp := by
    calc Pp * R = (R * A) * Pp * R := by rw [hRA, Matrix.one_mul]
      _ = R * (A * Pp) * R := by simp only [Matrix.mul_assoc]
      _ = R * (Pp * A) * R := by rw [hPpA]
      _ = R * Pp * (A * R) := by simp only [Matrix.mul_assoc]
      _ = R * Pp := by rw [hAR, Matrix.mul_one]
  -- each pure state with positive weight lies in the support
  have hPpP : ∀ x, w x ≠ 0 → Pp * pureDM (v x) = pureDM (v x) := by
    intro x hx
    set N : Matrix Q Q ℂ := 1 - Pp with hN
    have hNρ : N * ρb * Nᴴ = 0 := by
      rw [hN, Matrix.sub_mul, Matrix.one_mul, hPpρ, sub_self, Matrix.zero_mul]
    have hexpand : N * ρb * Nᴴ = ∑ y, (w y : ℂ) • (N * pureDM (v y) * Nᴴ) := by
      rw [hρb, Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      rw [Matrix.mul_smul, Matrix.smul_mul]
    have htr0 : ∑ y, (w y : ℂ) * (N * pureDM (v y) * Nᴴ).trace = 0 := by
      have := congrArg Matrix.trace hNρ
      rw [hexpand, Matrix.trace_sum, Matrix.trace_zero] at this
      simpa only [Matrix.trace_smul, smul_eq_mul] using this
    have hnn : ∀ y ∈ Finset.univ, 0 ≤ (w y : ℂ) * (N * pureDM (v y) * Nᴴ).trace := fun y _ =>
      mul_nonneg (hw0 y) ((hPpsd y).mul_mul_conjTranspose_same N).trace_nonneg
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp htr0 x (Finset.mem_univ x)
    have hwx : (w x : ℂ) ≠ 0 := by exact_mod_cast hx
    have htrx : (N * pureDM (v x) * Nᴴ).trace = 0 := (mul_eq_zero.mp hx0).resolve_left hwx
    have hT : N * pureDM (v x) * Nᴴ = 0 :=
      ((hPpsd x).mul_mul_conjTranspose_same N).trace_eq_zero_iff.mp htrx
    have h1 := mul_conjTranspose_eq_zero (pureDM (v x)) N (hPpsd x) hT
    have h2 : N * pureDM (v x) = 0 := by
      have := congrArg Matrix.conjTranspose h1
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh,
        Matrix.conjTranspose_zero] at this
      exact this
    rw [hN, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h2
    exact h2.symm
  have hPPp : ∀ x, w x ≠ 0 → pureDM (v x) * Pp = pureDM (v x) := by
    intro x hx
    have := congrArg Matrix.conjTranspose (hPpP x hx)
    rw [Matrix.conjTranspose_mul, hPh, hPph] at this
    exact this
  -- block forms of the two states
  set ρ := cqState w (fun x => pureDM (v x)) with hρdef
  set σ := Matrix.diagonal (fun x => (w x : ℂ)) ⊗ₖ ρb with hσdef
  have hρbd : ρ = bd (fun x => (w x : ℂ) • pureDM (v x)) := by
    ext ⟨x, q⟩ ⟨x', q'⟩
    simp only [hρdef, cqState, bd, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hσbd : σ = bd (fun x => (w x : ℂ) • ρb) := by
    ext ⟨x, q⟩ ⟨x', q'⟩
    simp only [hσdef, bd, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply,
      Matrix.diagonal_apply]
    split_ifs <;> simp
  have hσpsd : σ.PosSemidef :=
    Matrix.PosSemidef.kronecker (Matrix.posSemidef_diagonal_iff.mpr hw0) hρbpsd
  have hρpsd : ρ.PosSemidef := by
    have e : ρ = ∑ x, (w x : ℂ) • Matrix.vecMulVec
        (fun p : X × Q => if p.1 = x then v x p.2 else 0)
        (star (fun p : X × Q => if p.1 = x then v x p.2 else 0)) := by
      ext ⟨y, q⟩ ⟨y', q'⟩
      simp only [hρdef, cqState, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, pureDM, smul_eq_mul]
      by_cases h : y = y'
      · subst h
        rw [Finset.sum_eq_single y]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · rw [if_neg h]
        symm
        apply Finset.sum_eq_zero
        intro b _
        by_cases hb : y = b
        · subst hb; simp [Ne.symm h]
        · simp [hb]
    rw [e]
    exact Matrix.posSemidef_sum _ (fun x _ => (Matrix.posSemidef_vecMulVec_self_star _).smul (hw0 x))
  -- the support projection of `σ`
  set Pb : Matrix (X × Q) (X × Q) ℂ := bd (fun x => if w x = 0 then 0 else Pp) with hPb
  have hsuppσ : suppProj σ = Pb := by
    apply suppProj_eq_of σ Pb hσpsd.1
    · rw [hPb, bd_conjTranspose]
      apply bd_ext
      intro x
      split_ifs <;> simp [hPph]
    · rw [hPb, hσbd, bd_mul]
      apply bd_ext
      intro x
      split_ifs with h
      · simp [h]
      · rw [Matrix.mul_smul, hPpρ]
    · refine ⟨bd (fun x => if w x = 0 then 0 else ((w x : ℂ)⁻¹) • GPp), ?_⟩
      rw [hPb, hσbd, bd_mul]
      apply bd_ext
      intro x
      split_ifs with h
      · simp
      · have hwx : (w x : ℂ) ≠ 0 := by exact_mod_cast h
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hwx, one_smul, ← hPpG]
  -- the explicit solution
  set c : ℂ := ((u : ℂ) + 1) / u with hc
  set d : ℂ := 1 / (u : ℂ) with hd
  set Mb : X → Matrix Q Q ℂ := fun x => if w x = 0 then 0 else c • (pureDM (v x) * R) - d • Pp
    with hMb
  set M := bd Mb with hM
  have hblock : ∀ x, w x ≠ 0 →
      pureDM (v x) * Mb x + (u : ℂ) • (Mb x * ρb) = pureDM (v x) - ρb := by
    intro x hx
    have key : pureDM (v x) * R + (u : ℂ) • (pureDM (v x) * R * ρb) = pureDM (v x) := by
      calc pureDM (v x) * R + (u : ℂ) • (pureDM (v x) * R * ρb)
          = pureDM (v x) * R * A := by
            rw [hA, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
        _ = pureDM (v x) := by rw [Matrix.mul_assoc, hRA, Matrix.mul_one]
    have e1 : pureDM (v x) * Mb x = c • (pureDM (v x) * R) - d • pureDM (v x) := by
      simp only [hMb, if_neg hx]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, hPP, hPPp x hx]
    have e2 : Mb x * ρb = c • (pureDM (v x) * R * ρb) - d • ρb := by
      simp only [hMb, if_neg hx]
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, hPpρ]
    rw [e1, e2]
    linear_combination (norm := skip) c • key
    match_scalars <;> simp only [hc, hd] <;> field_simp <;> ring
  have hexact : ρ * M + (u : ℂ) • (M * σ) = ρ - σ := by
    rw [hρbd, hσbd, hM, bd_mul, bd_mul, bd_smul, bd_add, bd_sub]
    apply bd_ext
    intro x
    by_cases hx : w x = 0
    · simp [hMb, hx]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_comm (u : ℂ) (w x : ℂ), ← smul_add, hblock x hx,
        smul_sub]
  have hMPM : M = Pb * M * Pb := by
    rw [hPb, hM, bd_mul, bd_mul]
    apply bd_ext
    intro x
    by_cases hx : w x = 0
    · simp [hMb, hx]
    · simp only [hMb, if_neg hx]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, hPpPp, hPpPp, ← Matrix.mul_assoc, hPpP x hx, Matrix.mul_assoc, ← hPpR,
        ← Matrix.mul_assoc, hPPp x hx]
  have hsolM : IsFuSolution u ρ σ M := by
    refine ⟨?_, ?_⟩
    · rw [hsuppσ]; exact hMPM
    · rw [hexact]
  have hex := fuSolution_exists u hu ρ σ hρpsd hσpsd
  have hsol : IsFuSolution u ρ σ (fuSolution u ρ σ) := by
    unfold fuSolution
    rw [dif_pos hex]
    exact hex.choose_spec
  have hfu : fuSolution u ρ σ = M := fuSolution_unique u hu ρ σ hρpsd hσpsd _ _ hsol hsolM
  -- the trace computation
  have hblocktr : ∀ x, ((((w x : ℂ) • pureDM (v x) - (w x : ℂ) • ρb))ᴴ * Mb x).trace =
      c * (((w x : ℂ) • pureDM (v x)) * R).trace -
        c * (ρb * ((w x : ℂ) • pureDM (v x)) * R).trace := by
    intro x
    by_cases hx : w x = 0
    · simp [hMb, hx]
    · simp only [hMb, if_neg hx]
      have hstar : star (w x : ℂ) = (w x : ℂ) := Complex.conj_ofReal _
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hstar,
        hPh, hρbh, ← smul_sub, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        ← Matrix.mul_assoc, hPP, hPPp x hx, ← Matrix.mul_assoc, hρPp]
      simp only [Matrix.trace_sub, Matrix.trace_smul, trace_pureDM _ (hv x), htrρb, smul_eq_mul,
        Matrix.smul_mul, Matrix.mul_smul]
      ring
  unfold Fu
  rw [hfu, hρbd, hσbd, hM, bd_sub, bd_conjTranspose, bd_mul, trace_bd]
  simp only [hblocktr]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Matrix.trace_sum,
    ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum, ← hρb, ← mul_sub]
  have hcR : c = (((u + 1) / u : ℝ) : ℂ) := by rw [hc]; push_cast; ring
  rw [hcR, Complex.re_ofReal_mul]
  congr 2
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.trace_sub]

end InfoPotentialQIC.AuxA3

open InfoPotentialQIC InfoPotentialQIC.AuxA3 in
theorem solution {X Q : Type} [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q]
    (w : X → ℝ) (hw : IsDist w) (v : X → Q → ℂ) (hv : ∀ x, IsUnitVec (v x)) (u : ℝ)
    (hu : 0 < u) :
    Fu u (cqState w (fun x => pureDM (v x)))
        (Matrix.diagonal (fun x => (w x : ℂ)) ⊗ₖ ∑ x, (w x : ℂ) • pureDM (v x)) =
      (u + 1) / u * (Matrix.trace ((∑ x, (w x : ℂ) • pureDM (v x)) *
        (1 - ∑ x, (w x : ℂ) • pureDM (v x)) *
        (1 + (u : ℂ) • ∑ x, (w x : ℂ) • pureDM (v x))⁻¹)).re ∧
    (Fintype.card Q = 2 →
      (u + 1) / u * (Matrix.trace ((∑ x, (w x : ℂ) • pureDM (v x)) *
        (1 - ∑ x, (w x : ℂ) • pureDM (v x)) *
        (1 + (u : ℂ) • ∑ x, (w x : ℂ) • pureDM (v x))⁻¹)).re =
      phiU u (Matrix.det (∑ x, (w x : ℂ) • pureDM (v x))).re) := by
  refine ⟨part1_A3 w hw v hv u hu, fun hQ => ?_⟩
  have hw0 : ∀ x, (0 : ℂ) ≤ (w x : ℂ) := fun x => Complex.zero_le_real.mpr (hw.1 x)
  have hPpsd : ∀ x, (pureDM (v x)).PosSemidef := fun x => by
    rw [pureDM_eq]; exact Matrix.posSemidef_vecMulVec_self_star _
  have hρbpsd : (∑ x, (w x : ℂ) • pureDM (v x)).PosSemidef :=
    Matrix.posSemidef_sum _ (fun x _ => (hPpsd x).smul (hw0 x))
  have htrρb : (∑ x, (w x : ℂ) • pureDM (v x)).trace = 1 := by
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, trace_pureDM _ (hv _), smul_eq_mul, mul_one]
    exact_mod_cast hw.2
  exact qubit_part hQ _ hρbpsd htrρb u hu
