-- Prove2me | solution 1 for OnlineShadow.LogRate.eq_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:09:59.144462+00:00
-- url     : https://prove2.me/submissions/6db7fe7b-ac57-4ba3-ad65-ddf55ebf6d45

import Mathlib
import Definitions.hex_74.hex_4f.Def_ShadowTomography_UpperBound_IsEffect
import Definitions.hex_cf.hex_ae.Def_OnlineShadow_LogRate_measChannel

open scoped Matrix ComplexOrder

open OnlineShadow.LogRate

/-- The functional-calculus square root of a positive semidefinite matrix squares to it. -/
private lemma sqrt_mul_sqrt_of_psd {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hM : M.PosSemidef) : cfc Real.sqrt M * cfc Real.sqrt M = M := by
  have hsa : IsSelfAdjoint M := hM.isHermitian
  rw [← cfc_mul (fun x => Real.sqrt x) (fun x => Real.sqrt x) M]
  conv_rhs => rw [← cfc_id' ℝ M]
  apply cfc_congr
  intro x hx
  have hx0 : 0 ≤ x := by
    rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hM.eigenvalues_nonneg i
  simp [Real.mul_self_sqrt hx0]

/-- The functional-calculus square root of a matrix is Hermitian. -/
private lemma sqrt_conjTranspose {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    (cfc Real.sqrt M)ᴴ = cfc Real.sqrt M := by
  have h : IsSelfAdjoint (cfc Real.sqrt M) := cfc_predicate Real.sqrt M
  rw [← Matrix.star_eq_conjTranspose]
  exact h

/-- Algebraic core: for Hermitian commuting `a, b` with `a² + b² = 1`, the matrix
`a + i b` is unitary and `(1/2)(U† X U + U X U†) = a X a + b X b`. -/
private lemma core {ι : Type} [Fintype ι] [DecidableEq ι] (a b : Matrix ι ι ℂ)
    (haH : aᴴ = a) (hbH : bᴴ = b) (hcomm : a * b = b * a) (hsum : a * a + b * b = 1) :
    (a + Complex.I • b) ∈ Matrix.unitaryGroup ι ℂ ∧
      ∀ X : Matrix ι ι ℂ, b * X * b + a * X * a =
        (1 / 2 : ℂ) • ((a + Complex.I • b)ᴴ * X * (a + Complex.I • b) +
          (a + Complex.I • b) * X * (a + Complex.I • b)ᴴ) := by
  have hUH : (a + Complex.I • b)ᴴ = a - Complex.I • b := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, haH, hbH, Complex.star_def,
      Complex.conj_I, neg_smul, sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hUH]
    have e : (a + Complex.I • b) * (a - Complex.I • b)
        = (a * a + b * b) + Complex.I • (b * a - a * b) := by
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
      match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
    rw [e, hsum, hcomm, sub_self, smul_zero, add_zero]
  · intro X
    rw [hUH]
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_add, smul_sub]
    match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℂ)
    (hF : ShadowTomography.UpperBound.IsEffect F) :
    let U := cfc Real.sqrt (1 - F) + Complex.I • cfc Real.sqrt F
    U ∈ Matrix.unitaryGroup ι ℂ ∧
      ∀ X : Matrix ι ι ℂ, measChannel F X = (1 / 2 : ℂ) • (Uᴴ * X * U + U * X * Uᴴ) := by
  obtain ⟨hF0, hF1⟩ := hF
  have ha2 : cfc Real.sqrt (1 - F) * cfc Real.sqrt (1 - F) = 1 - F :=
    sqrt_mul_sqrt_of_psd (1 - F) hF1
  have hb2 : cfc Real.sqrt F * cfc Real.sqrt F = F := sqrt_mul_sqrt_of_psd F hF0
  have hcomm : cfc Real.sqrt (1 - F) * cfc Real.sqrt F =
      cfc Real.sqrt F * cfc Real.sqrt (1 - F) := by
    have h1 : Commute (cfc Real.sqrt F) F := Commute.cfc_real (Commute.refl F) Real.sqrt
    have h2 : Commute (1 - F) (cfc Real.sqrt F) := (Commute.one_left _).sub_left h1.symm
    exact (Commute.cfc_real h2 Real.sqrt).eq
  have hsum : cfc Real.sqrt (1 - F) * cfc Real.sqrt (1 - F) + cfc Real.sqrt F * cfc Real.sqrt F
      = 1 := by
    rw [ha2, hb2, sub_add_cancel]
  exact core (cfc Real.sqrt (1 - F)) (cfc Real.sqrt F) (sqrt_conjTranspose (1 - F))
    (sqrt_conjTranspose F) hcomm hsum
