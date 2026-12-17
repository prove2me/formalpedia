-- Prove2me | solution 1 for XiaoAffineDiag.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:15:07.520164+00:00
-- url     : https://prove2.me/submissions/7a069ca3-22db-407d-b97f-1c2c7878924d

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_25.hex_c8.Def_XiaoAffineDiag_cliffordLevel
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup
import Theorems.hex_20.hex_b8.Thm_XiaoAffineDiag_proposition_5

open Matrix

open XiaoAffineDiag

private lemma signOf_sub' (b c : ZMod 2) : signOf (b - c) = signOf b * signOf c := by
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h2 b with rfl | rfl <;> rcases h2 c with rfl | rfl <;>
    simp [signOf, show (0 : ZMod 2) - 1 = 1 from by decide, show (1 : ZMod 2) ≠ 0 from by decide]

private lemma xMat_mul_apply' {n : ℕ} (a : Bits n) (M : Op n) (u v : Bits n) :
    (xMat a * M) u v = M (u - a) v := by
  simp only [Matrix.mul_apply, xMat]
  rw [Finset.sum_eq_single (u - a)]
  · simp
  · intro b _ hb
    have : u ≠ b + a := by
      intro h; apply hb; rw [h]; abel
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mul_star_xMat_apply' {n : ℕ} (a : Bits n) (M : Op n) (u v : Bits n) :
    (M * star (xMat a)) u v = M u (v - a) := by
  simp only [Matrix.mul_apply, Matrix.star_apply, xMat]
  rw [Finset.sum_eq_single (v - a)]
  · simp
  · intro b _ hb
    have : v ≠ b + a := by
      intro h; apply hb; rw [h]; abel
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma conj_xMat_pauli' {n : ℕ} (a : Bits n) (p : PauliString n) :
    xMat a * pauliMat p * star (xMat a) = signOf (p.z ⬝ᵥ a) • pauliMat p := by
  ext u v
  rw [mul_star_xMat_apply', xMat_mul_apply']
  simp only [pauliMat, Matrix.smul_apply, smul_eq_mul, zMat, Matrix.mul_diagonal, xMat]
  have hc : (u - a = v - a + p.x) ↔ (u = v + p.x) := by
    rw [sub_add_eq_add_sub, sub_left_inj]
  rw [dotProduct_sub, signOf_sub']
  by_cases h : u = v + p.x
  · rw [if_pos (hc.mpr h), if_pos h]; ring
  · rw [if_neg (fun h' => h (hc.mp h')), if_neg h]; ring

theorem solution (n : ℕ) :
    (∀ ℓ : ℕ, 2 ≤ ℓ → ∀ E₁ ∈ xdLevel n (ℓ - 1), ∀ E₂ ∈ xdLevel n (ℓ - 1),
      E₁ * E₂ * E₁⁻¹ * E₂⁻¹ ∈ diagLevel n (ℓ - 2)) ∧
    xdLevel n 2 ⊆ cliffordLevel n 2 ∧
    (∀ U : UG n, U ∈ diagLevel n 1 ↔
      ∃ (ϕ : ℝ) (z : Bits n), (U : Op n) = Complex.exp (ϕ * Complex.I) • zMat z) := by
  refine ⟨fun ℓ hℓ => (proposition_5 n ℓ hℓ).2, ?_, ?_⟩
  · intro U hU
    obtain ⟨D, hD, a, hUa⟩ := hU
    show ∀ e ∈ pauliGroup n, U * e * U⁻¹ ∈ cliffordLevel n 1
    intro e he
    obtain ⟨p, hp⟩ := he
    have hDc : D ∈ cliffordLevel n 2 := hD.1
    have h1 : D * e * D⁻¹ ∈ cliffordLevel n 1 := hDc e ⟨p, hp⟩
    obtain ⟨ϕ, q, hq⟩ := h1
    have key : ((U * e * U⁻¹ : UG n) : Op n) =
        signOf (p.z ⬝ᵥ a) • ((D * e * D⁻¹ : UG n) : Op n) := by
      simp only [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val]
      have hU' : U.1 = D.1 * xMat a := hUa
      rw [hU', star_mul, hp]
      rw [show D.1 * xMat a * pauliMat p * (star (xMat a) * star D.1)
          = D.1 * (xMat a * pauliMat p * star (xMat a)) * star D.1 by
            simp only [Matrix.mul_assoc]]
      rw [conj_xMat_pauli', Matrix.mul_smul, Matrix.smul_mul]
    show ∃ (ϕ' : ℝ) (q' : PauliString n), ((U * e * U⁻¹ : UG n) : Op n) =
      Complex.exp (ϕ' * Complex.I) • pauliMat q'
    rw [key, hq, smul_smul]
    by_cases hz : p.z ⬝ᵥ a = 0
    · exact ⟨ϕ, q, by simp [signOf, hz]⟩
    · refine ⟨ϕ + Real.pi, q, ?_⟩
      congr 1
      simp only [signOf, hz, if_false]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
  · intro U
    constructor
    · rintro ⟨hU1, hdiag⟩
      obtain ⟨ϕ, p, hp⟩ := hU1
      have hx : p.x = 0 := by
        by_contra hx
        have h0 := hdiag p.x 0 hx
        rw [hp] at h0
        simp [pauliMat, Matrix.smul_apply, xMat, zMat, Matrix.mul_diagonal, signOf] at h0
      refine ⟨ϕ + (p.phase.val : ℝ) * (Real.pi / 2), p.z, ?_⟩
      rw [hp]
      have hxm : xMat p.x = (1 : Op n) := by
        rw [hx]; ext u v; simp [xMat, Matrix.one_apply]
      rw [pauliMat, hxm, Matrix.one_mul, smul_smul]
      congr 1
      have hI : Complex.I ^ p.phase.val =
          Complex.exp ((p.phase.val : ℂ) * (Real.pi / 2 * Complex.I)) := by
        rw [Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
      rw [hI, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · rintro ⟨ϕ, z, hz⟩
      refine ⟨⟨ϕ, ⟨0, 0, z⟩, ?_⟩, ?_⟩
      · have hxm : xMat (0 : Bits n) = (1 : Op n) := by
          ext u v; simp [xMat, Matrix.one_apply]
        rw [hz]
        simp [pauliMat, hxm]
      · intro u v huv
        have : (U : Op n) u v = (Complex.exp (ϕ * Complex.I) • zMat z) u v := by rw [hz]
        rw [this]
        simp [zMat, Matrix.diagonal_apply_ne _ huv]
