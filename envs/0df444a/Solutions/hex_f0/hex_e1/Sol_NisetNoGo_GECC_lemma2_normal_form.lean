-- Prove2me | solution 1 for NisetNoGo.GECC.lemma2_normal_form
-- status  : ACCEPTED   (prove)
-- author  : @utkuokur
-- created : 2026-12-03T13:26:02.787251+00:00
-- url     : https://prove2.me/submissions/c7bb9d83-eff2-48b5-8b04-625c0d04085c

import Definitions.hex_3a.hex_21.Def_NisetNoGo_GECC_Setup

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open QAlgorithms.Papers.Independent.Frontier30.P13
open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)
open scoped ComplexOrder
open Matrix

namespace NisetNoGo.GECC.Normal

/-- The position coordinate of the single mode. -/
abbrev X : ModeQuadrature (Fin 1) := (0, false)

/-- The momentum coordinate of the single mode. -/
abbrev P : ModeQuadrature (Fin 1) := (0, true)

theorem sum_q1 {β : Type*} [AddCommMonoid β] (f : ModeQuadrature (Fin 1) → β) :
    ∑ q, f q = f X + f P := by
  rw [Fintype.sum_prod_type]
  simp [add_comm]

theorem det_mq {R : Type*} [CommRing R]
    (A : Matrix (ModeQuadrature (Fin 1)) (ModeQuadrature (Fin 1)) R) :
    A.det = A X X * A P P - A X P * A P X := by
  let e : Fin 2 ≃ ModeQuadrature (Fin 1) :=
    finTwoEquiv.trans (Equiv.uniqueProd Bool (Fin 1)).symm
  rw [← Matrix.det_submatrix_equiv_self e A, Matrix.det_fin_two]
  rfl

theorem c_mul {a b c : Type*} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ) :
    complexify (A * B) = complexify A * complexify B := by
  ext i j
  simp [complexify, Matrix.mul_apply]

theorem c_sub {a b : Type*} (A B : Matrix a b ℝ) :
    complexify (A - B) = complexify A - complexify B := by
  ext i j
  simp [complexify]

theorem c_conjTranspose {a b : Type*} (A : Matrix a b ℝ) :
    (complexify A)ᴴ = complexify Aᵀ := by
  ext i j
  simp [complexify, Matrix.conjTranspose_apply]

/-- For one mode, `B J Bᵀ = (det B) J`. -/
theorem sympl (B : Matrix (ModeQuadrature (Fin 1)) (ModeQuadrature (Fin 1)) ℝ) :
    B * phaseJ (Fin 1) * Bᵀ = B.det • phaseJ (Fin 1) := by
  ext ⟨k, a⟩ ⟨l, b⟩
  have hk : k = 0 := Subsingleton.elim _ _
  have hl : l = 0 := Subsingleton.elim _ _
  subst hk hl
  rw [det_mq]
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, sum_q1, phaseJ, Matrix.transpose_apply] <;> ring

theorem det_phaseShift (θ : ℝ) : (phaseShift θ).det = 1 := by
  rw [det_mq]
  simp [phaseShift]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem det_squeezer (s : ℝ) : (squeezer s).det = 1 := by
  rw [det_mq]
  simp [squeezer, Matrix.diagonal_apply]
  rw [← Real.exp_add]
  simp

/-- Symplectic changes of coordinates preserve complete positivity. -/
theorem cp_congr (M N A B : Matrix (ModeQuadrature (Fin 1)) (ModeQuadrature (Fin 1)) ℝ)
    (hA : A.det = 1) (hB : B.det = 1) (hT : IsCPChannel M N) :
    IsCPChannel (A * M * B) (A * N * Aᵀ) := by
  obtain ⟨hsym, hpsd⟩ := hT
  have hBJ : B * phaseJ (Fin 1) * Bᵀ = phaseJ (Fin 1) := by rw [sympl, hB, one_smul]
  have hAJ : A * phaseJ (Fin 1) * Aᵀ = phaseJ (Fin 1) := by rw [sympl, hA, one_smul]
  have e : A * M * B * phaseJ (Fin 1) * (A * M * B)ᵀ =
      A * (M * (B * phaseJ (Fin 1) * Bᵀ) * Mᵀ) * Aᵀ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have h1 : phaseJ (Fin 1) - A * M * B * phaseJ (Fin 1) * (A * M * B)ᵀ =
      A * (phaseJ (Fin 1) - M * phaseJ (Fin 1) * Mᵀ) * Aᵀ := by
    rw [e, hBJ, Matrix.mul_sub, Matrix.sub_mul, hAJ]
  refine ⟨?_, ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hsym, Matrix.mul_assoc]
  · have key : complexify (A * N * Aᵀ) -
        Complex.I • complexify (phaseJ (Fin 1) - A * M * B * phaseJ (Fin 1) * (A * M * B)ᵀ) =
        complexify A * (complexify N -
          Complex.I • complexify (phaseJ (Fin 1) - M * phaseJ (Fin 1) * Mᵀ)) * (complexify A)ᴴ := by
      rw [h1]
      simp only [c_mul, c_sub, c_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc]
    rw [key]
    exact hpsd.mul_mul_conjTranspose_same _

/-- Polar coordinates in the plane. -/
theorem polar (x y : ℝ) :
    ∃ a : ℝ, x = Real.sqrt (x ^ 2 + y ^ 2) * Real.cos a ∧
      y = Real.sqrt (x ^ 2 + y ^ 2) * Real.sin a := by
  by_cases h : x ^ 2 + y ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨0, by simp [hx, hy], by simp [hx, hy]⟩
  · have hpos : 0 < Real.sqrt (x ^ 2 + y ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h))
    have hnorm : ‖(⟨x, y⟩ : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1
      ring
    have hz0 : (⟨x, y⟩ : ℂ) ≠ 0 := by
      intro h0
      apply h
      have hx : x = 0 := by simpa using congrArg Complex.re h0
      have hy : y = 0 := by simpa using congrArg Complex.im h0
      simp [hx, hy]
    refine ⟨(⟨x, y⟩ : ℂ).arg, ?_, ?_⟩
    · rw [Complex.cos_arg hz0, hnorm]
      show x = Real.sqrt (x ^ 2 + y ^ 2) * (x / Real.sqrt (x ^ 2 + y ^ 2))
      field_simp
    · rw [Complex.sin_arg, hnorm]
      show y = Real.sqrt (x ^ 2 + y ^ 2) * (y / Real.sqrt (x ^ 2 + y ^ 2))
      field_simp

/-- The algebra behind the diagonalisation by two rotations. -/
theorem rot (m11 m12 m21 m22 Q R c1 s1 c2 s2 : ℝ) (h1 : c1 ^ 2 + s1 ^ 2 = 1)
    (h2 : c2 ^ 2 + s2 ^ 2 = 1)
    (hE : (m11 + m22) / 2 = Q * (c2 * c1 - s2 * s1))
    (hH : (m21 - m12) / 2 = Q * (s2 * c1 + c2 * s1))
    (hF : (m11 - m22) / 2 = R * (c2 * c1 + s2 * s1))
    (hG : (m21 + m12) / 2 = R * (s2 * c1 - c2 * s1)) :
    (c2 * m11 + s2 * m21) * c1 - (c2 * m12 + s2 * m22) * s1 = Q + R ∧
    (c2 * m11 + s2 * m21) * s1 + (c2 * m12 + s2 * m22) * c1 = 0 ∧
    (-s2 * m11 + c2 * m21) * c1 - (-s2 * m12 + c2 * m22) * s1 = 0 ∧
    (-s2 * m11 + c2 * m21) * s1 + (-s2 * m12 + c2 * m22) * c1 = Q - R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (c1 * c2 - s1 * s2) * hE + (c1 * c2 + s1 * s2) * hF +
      (c1 * s2 - s1 * c2) * hG + (c1 * s2 + s1 * c2) * hH +
      (Q + R) * (c2 ^ 2 + s2 ^ 2) * h1 + (Q + R) * h2
  · linear_combination (c1 * s2 + s1 * c2) * hE - (c1 * s2 - s1 * c2) * hF +
      (c1 * c2 + s1 * s2) * hG - (c1 * c2 - s1 * s2) * hH
  · linear_combination (-(c1 * s2 + s1 * c2)) * hE - (c1 * s2 - s1 * c2) * hF +
      (c1 * c2 + s1 * s2) * hG + (c1 * c2 - s1 * s2) * hH
  · linear_combination (c1 * c2 - s1 * s2) * hE - (c1 * c2 + s1 * s2) * hF -
      (c1 * s2 - s1 * c2) * hG + (c1 * s2 + s1 * c2) * hH +
      (Q - R) * (c2 ^ 2 + s2 ^ 2) * h1 + (Q - R) * h2

/-- Two rotations bring a real `2 × 2` matrix to diagonal form `diag (Q + R, Q - R)`. -/
theorem rotate_diag (M : Matrix (ModeQuadrature (Fin 1)) (ModeQuadrature (Fin 1)) ℝ) :
    ∃ θ₁ θ₂ Q R : ℝ, 0 ≤ Q ∧ 0 ≤ R ∧ M.det = Q ^ 2 - R ^ 2 ∧
      (phaseShift θ₂ * M * phaseShift θ₁) X X = Q + R ∧
      (phaseShift θ₂ * M * phaseShift θ₁) X P = 0 ∧
      (phaseShift θ₂ * M * phaseShift θ₁) P X = 0 ∧
      (phaseShift θ₂ * M * phaseShift θ₁) P P = Q - R := by
  obtain ⟨a2, hE, hH⟩ := polar ((M X X + M P P) / 2) ((M P X - M X P) / 2)
  obtain ⟨a1, hF, hG⟩ := polar ((M X X - M P P) / 2) ((M P X + M X P) / 2)
  have hQ2 := Real.sq_sqrt (show 0 ≤ ((M X X + M P P) / 2) ^ 2 + ((M P X - M X P) / 2) ^ 2 by
    positivity)
  have hR2 := Real.sq_sqrt (show 0 ≤ ((M X X - M P P) / 2) ^ 2 + ((M P X + M X P) / 2) ^ 2 by
    positivity)
  have hQ0 := Real.sqrt_nonneg (((M X X + M P P) / 2) ^ 2 + ((M P X - M X P) / 2) ^ 2)
  have hR0 := Real.sqrt_nonneg (((M X X - M P P) / 2) ^ 2 + ((M P X + M X P) / 2) ^ 2)
  generalize Real.sqrt (((M X X + M P P) / 2) ^ 2 + ((M P X - M X P) / 2) ^ 2) = Q at *
  generalize Real.sqrt (((M X X - M P P) / 2) ^ 2 + ((M P X + M X P) / 2) ^ 2) = R at *
  have e2 : a2 = (a1 + a2) / 2 + (a2 - a1) / 2 := by ring
  have e1 : a1 = (a1 + a2) / 2 - (a2 - a1) / 2 := by ring
  rw [e2, Real.cos_add] at hE
  rw [e2, Real.sin_add] at hH
  rw [e1, Real.cos_sub] at hF
  rw [e1, Real.sin_sub] at hG
  obtain ⟨r1, r2, r3, r4⟩ := rot (M X X) (M X P) (M P X) (M P P) Q R
    (Real.cos ((a2 - a1) / 2)) (Real.sin ((a2 - a1) / 2))
    (Real.cos ((a1 + a2) / 2)) (Real.sin ((a1 + a2) / 2))
    (Real.cos_sq_add_sin_sq _) (Real.cos_sq_add_sin_sq _) hE hH hF hG
  refine ⟨(a2 - a1) / 2, (a1 + a2) / 2, Q, R, hQ0, hR0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_mq]
    nlinarith [hQ2, hR2]
  · simp only [Matrix.mul_apply, sum_q1, phaseShift]
    simp
    linear_combination r1
  · simp only [Matrix.mul_apply, sum_q1, phaseShift]
    simp
    linear_combination r2
  · simp only [Matrix.mul_apply, sum_q1, phaseShift]
    simp
    linear_combination r3
  · simp only [Matrix.mul_apply, sum_q1, phaseShift]
    simp
    linear_combination r4

end NisetNoGo.GECC.Normal

open NisetNoGo.GECC NisetNoGo.GECC.Normal in
theorem solution
    (M N : Matrix (ModeQuadrature (Fin 1)) (ModeQuadrature (Fin 1)) ℝ)
    (hT : IsCPChannel M N) :
    (∀ θ₁ θ₂ s : ℝ,
      (squeezer s * phaseShift θ₂ * M * phaseShift θ₁).det = M.det ∧
      (squeezer s * phaseShift θ₂ * N * (phaseShift θ₂).transpose *
        (squeezer s).transpose).det = N.det ∧
      IsCPChannel (squeezer s * phaseShift θ₂ * M * phaseShift θ₁)
        (squeezer s * phaseShift θ₂ * N * (phaseShift θ₂).transpose *
          (squeezer s).transpose)) ∧
    (0 < M.det → ∃ θ₁ θ₂ s : ℝ,
      squeezer s * phaseShift θ₂ * M * phaseShift θ₁ =
        Real.sqrt M.det • (1 : Matrix (ModeQuadrature (Fin 1))
          (ModeQuadrature (Fin 1)) ℝ)) ∧
    (M.det < 0 → ∃ θ₁ θ₂ s : ℝ,
      squeezer s * phaseShift θ₂ * M * phaseShift θ₁ =
        Real.sqrt (-M.det) • reversal (Fin 1)) := by
  obtain ⟨θ₁, θ₂, Q, R, hQ, hR, hdet, hXX, hXP, hPX, hPP⟩ := rotate_diag M
  refine ⟨?_, ?_, ?_⟩
  · -- determinants and complete positivity are preserved
    intro θ₁ θ₂ s
    have hA : (squeezer s * phaseShift θ₂).det = 1 := by
      rw [Matrix.det_mul, det_squeezer, det_phaseShift, mul_one]
    have hN : squeezer s * phaseShift θ₂ * N * (phaseShift θ₂).transpose * (squeezer s).transpose =
        squeezer s * phaseShift θ₂ * N * (squeezer s * phaseShift θ₂)ᵀ := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_mul, hA, det_phaseShift, one_mul, mul_one]
    · rw [hN, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hA, one_mul, mul_one]
    · rw [hN]
      exact cp_congr M N _ _ hA (det_phaseShift θ₁) hT
  · -- positive determinant: the normal form is a multiple of the identity
    intro hpos
    have hQR : R < Q := by
      by_contra h
      have : Q ≤ R := not_lt.mp h
      nlinarith
    have hsd : 0 < Real.sqrt M.det := Real.sqrt_pos.mpr hpos
    have hmul : Real.sqrt M.det * Real.sqrt M.det = M.det := Real.mul_self_sqrt hpos.le
    have hx : 0 < (Q + R) / Real.sqrt M.det := div_pos (by linarith) hsd
    have hne : Q + R ≠ 0 := by linarith
    refine ⟨θ₁, θ₂, Real.log ((Q + R) / Real.sqrt M.det), ?_⟩
    have hassoc : squeezer (Real.log ((Q + R) / Real.sqrt M.det)) * phaseShift θ₂ * M *
        phaseShift θ₁ = squeezer (Real.log ((Q + R) / Real.sqrt M.det)) *
          (phaseShift θ₂ * M * phaseShift θ₁) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    generalize phaseShift θ₂ * M * phaseShift θ₁ = Y at hXX hXP hPX hPP ⊢
    ext ⟨k, a⟩ ⟨l, b⟩
    have hk : k = 0 := Subsingleton.elim _ _
    have hl : l = 0 := Subsingleton.elim _ _
    subst hk hl
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, sum_q1, squeezer, Matrix.diagonal_apply, Matrix.one_apply, hXX, hXP,
        hPX, hPP, Real.exp_neg, Real.exp_log hx]
    · field_simp
    · rw [div_mul_eq_mul_div, div_eq_iff hsd.ne']
      nlinarith
  · -- negative determinant: the normal form is a multiple of the reversal
    intro hneg
    have hQR : Q < R := by
      by_contra h
      have : R ≤ Q := not_lt.mp h
      nlinarith
    have hpos : 0 < -M.det := by linarith
    have hsd : 0 < Real.sqrt (-M.det) := Real.sqrt_pos.mpr hpos
    have hmul : Real.sqrt (-M.det) * Real.sqrt (-M.det) = -M.det := Real.mul_self_sqrt hpos.le
    have hx : 0 < (Q + R) / Real.sqrt (-M.det) := div_pos (by linarith) hsd
    have hne : Q + R ≠ 0 := by linarith
    refine ⟨θ₁, θ₂, Real.log ((Q + R) / Real.sqrt (-M.det)), ?_⟩
    have hassoc : squeezer (Real.log ((Q + R) / Real.sqrt (-M.det))) * phaseShift θ₂ * M *
        phaseShift θ₁ = squeezer (Real.log ((Q + R) / Real.sqrt (-M.det))) *
          (phaseShift θ₂ * M * phaseShift θ₁) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    generalize phaseShift θ₂ * M * phaseShift θ₁ = Y at hXX hXP hPX hPP ⊢
    ext ⟨k, a⟩ ⟨l, b⟩
    have hk : k = 0 := Subsingleton.elim _ _
    have hl : l = 0 := Subsingleton.elim _ _
    subst hk hl
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, sum_q1, squeezer, Matrix.diagonal_apply, reversal, hXX, hXP,
        hPX, hPP, Real.exp_neg, Real.exp_log hx]
    · field_simp
    · rw [div_mul_eq_mul_div, div_eq_iff hsd.ne']
      nlinarith
