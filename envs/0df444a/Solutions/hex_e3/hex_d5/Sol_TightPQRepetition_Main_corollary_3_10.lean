-- Prove2me | solution 1 for TightPQRepetition.Main.corollary_3_10
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:41:21.591893+00:00
-- url     : https://prove2.me/submissions/59bcecbc-eab4-4406-9aa3-1a5fa30e518b

import Mathlib
import Definitions.hex_2a.hex_b9.Def_TightPQRepetition_Main_Jordan

section
open scoped InnerProductSpace

namespace TightPQRepetition.Main.Dev.C310

theorem pyth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}
    [DecidableEq ι] (x : ι → H) (hx : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℂ = 0) (s : Finset ι) :
    ‖∑ i ∈ s, x i‖ ^ 2 = ∑ i ∈ s, ‖x i‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have h0 : ⟪x a, ∑ i ∈ s, x i⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi => hx a i (by rintro rfl; exact ha hi)
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
    nlinarith [this]

theorem pyth_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (x : ι → H) (hx : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℂ = 0) (c : ι → ℂ) :
    ‖∑ i, c i • x i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 * ‖x i‖ ^ 2 := by
  rw [pyth (fun i => c i • x i) (fun i j hij => by
    simp [inner_smul_left, inner_smul_right, hx i j hij])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_smul, mul_pow]

theorem main {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (PA PB : H →L[ℂ] H) (hA : IsHermitianProjector PA)
    (hB : IsHermitianProjector PB) (J : JordanDecomposition PA PB) (ε δ p : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (U : H →L[ℂ] H) (hU : IsRotationUnitary J ε δ U)
    (ψ : H) (hψ : ‖ψ‖ = 1) (hmem : PA ψ = ψ) (α : J.idx → ℂ)
    (hα : ψ = ∑ j, α j • J.v j)
    (hp : ∑ j, (if J.sv j < δ then ‖α j‖ ^ 2 else 0) ≤ p) :
    ‖U ψ - PB (U ψ)‖ ^ 2 ≤ p + 2 * ε := by
  classical
  obtain ⟨hUu, sv', hPBU, hsv'⟩ := hU
  have hvmem : ∀ j, J.v j ∈ J.S j := fun j => by
    rw [J.span_v j]; exact Submodule.subset_span (by simp)
  have hwmem : ∀ j, J.w j ∈ J.S j := fun j => by
    rw [J.span_w j]; exact Submodule.subset_span (by simp)
  have hvo : ∀ i j, i ≠ j → ⟪J.v i, J.v j⟫_ℂ = 0 := fun i j hij =>
    (Submodule.isOrtho_iff_inner_eq.mp (J.orthogonal i j hij)) _ (hvmem i) _ (hvmem j)
  have hwo : ∀ i j, i ≠ j → ⟪J.w i, J.w j⟫_ℂ = 0 := fun i j hij =>
    (Submodule.isOrtho_iff_inner_eq.mp (J.orthogonal i j hij)) _ (hwmem i) _ (hwmem j)
  have hvn : ∀ j, ‖J.v j‖ = 0 ∨ ‖J.v j‖ = 1 := fun j => by
    rcases J.dim j with h | h
    · rcases (J.one_dim j h).1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inr h1
      · left; simp [h1]
    · exact Or.inr (J.two_dim j h).1
  have hwn : ∀ j, ‖J.w j‖ = 0 ∨ ‖J.w j‖ = 1 := fun j => by
    rcases J.dim j with h | h
    · rcases (J.one_dim j h).2 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inr h1
      · left; simp [h1]
    · exact Or.inr (J.two_dim j h).2.2.2.1
  have hne : ∀ j, δ ≤ J.sv j → ‖J.v j‖ = 1 ∧ ‖J.w j‖ = 1 := fun j hj => by
    have h1 : J.v j ≠ 0 := fun h => by
      have := J.overlap j
      rw [h, inner_zero_right] at this
      have h2 : J.sv j = 0 := by exact_mod_cast this.symm
      linarith
    have h2 : J.w j ≠ 0 := fun h => by
      have := J.overlap j
      rw [h, inner_zero_left] at this
      have h2 : J.sv j = 0 := by exact_mod_cast this.symm
      linarith
    refine ⟨?_, ?_⟩
    · rcases hvn j with h | h
      · exact absurd (norm_eq_zero.mp h) h1
      · exact h
    · rcases hwn j with h | h
      · exact absurd (norm_eq_zero.mp h) h2
      · exact h
  have hinner : ∀ j, ⟪J.v j, ψ⟫_ℂ = α j * ((‖J.v j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [hα, inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    · intro i _ hij; rw [inner_smul_right, hvo j i (Ne.symm hij), mul_zero]
    · simp
  -- PB (U ψ)
  have e1 : PB (U ψ) = ∑ j, ((sv' j : ℂ) * ⟪J.v j, ψ⟫_ℂ) • J.w j := by
    have : PB (U ψ) = (PB * U * PA) ψ := by
      simp [ContinuousLinearMap.mul_apply, hmem]
    rw [this, hPBU]
    simp [ketBra, ContinuousLinearMap.sum_apply, mul_smul]
  have hnorm : ‖PB (U ψ)‖ ^ 2 = ∑ j, ‖(sv' j : ℂ) * ⟪J.v j, ψ⟫_ℂ‖ ^ 2 * ‖J.w j‖ ^ 2 := by
    rw [e1]; exact pyth_smul _ hwo _
  have hpar : 1 = ∑ j, ‖α j‖ ^ 2 * ‖J.v j‖ ^ 2 := by
    have := pyth_smul J.v hvo α
    rw [← hα, hψ] at this
    simpa using this
  set T := ∑ j, (if δ ≤ J.sv j then ‖α j‖ ^ 2 else 0) with hT
  have hsum : 1 ≤ T + p := by
    have : ∑ j, ‖α j‖ ^ 2 * ‖J.v j‖ ^ 2 ≤
        ∑ j, ((if δ ≤ J.sv j then ‖α j‖ ^ 2 else 0) + (if J.sv j < δ then ‖α j‖ ^ 2 else 0)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h : δ ≤ J.sv j
      · have h' : ¬ J.sv j < δ := not_lt.mpr h
        simp [h, h', (hne j h).1]
      · have h' : J.sv j < δ := not_le.mp h
        have : ‖J.v j‖ ^ 2 ≤ 1 := by
          rcases hvn j with h1 | h1 <;> rw [h1] <;> norm_num
        simp only [h, h', if_false, if_true, zero_add]
        nlinarith [sq_nonneg ‖α j‖]
    rw [Finset.sum_add_distrib] at this
    linarith
  have hlow : (1 - ε) ^ 2 * T ≤ ‖PB (U ψ)‖ ^ 2 := by
    rw [hnorm, hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h : δ ≤ J.sv j
    · obtain ⟨h1, h2⟩ := hne j h
      have hs : 1 - ε ≤ sv' j := ((hsv' j).1 h).1
      have : ⟪J.v j, ψ⟫_ℂ = α j := by rw [hinner, h1]; simp
      rw [this, if_pos h, h2, norm_mul]
      have : ‖(sv' j : ℂ)‖ = |sv' j| := by simp
      rw [this, abs_of_nonneg (by linarith)]
      have : 0 ≤ 1 - ε := by linarith
      have h5 := mul_le_mul_of_nonneg_right hs (norm_nonneg (α j))
      have h6 := pow_le_pow_left₀ (mul_nonneg this (norm_nonneg (α j))) h5 2
      nlinarith [h6]
    · rw [if_neg h, mul_zero]; positivity
  -- projection
  have hy : ‖U ψ‖ = 1 := by
    have h1 : (ContinuousLinearMap.adjoint U) * U = 1 := by
      have := Unitary.star_mul_self_of_mem hUu
      simpa [ContinuousLinearMap.star_eq_adjoint] using this
    have h2 : ⟪U ψ, U ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right U ψ (U ψ)]
      have : (ContinuousLinearMap.adjoint U) (U ψ) = ψ := by
        have := congrArg (fun f => f ψ) h1; simpa using this
      rw [this]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hψ] at h2
    have h3 : ‖U ψ‖ ^ 2 = 1 := by exact_mod_cast (by simpa using h2 : ((‖U ψ‖ : ℝ) : ℂ) ^ 2 = 1)
    nlinarith [norm_nonneg (U ψ)]
  have hsa : (PB : H →ₗ[ℂ] H).IsSymmetric := by
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB.1)
  have hid : ∀ y, PB (PB y) = PB y := fun y => by
    have := congrArg (fun f => f y) hB.2.eq; simpa using this
  have hperp : ‖U ψ - PB (U ψ)‖ ^ 2 = ‖U ψ‖ ^ 2 - ‖PB (U ψ)‖ ^ 2 := by
    have h0 : ⟪PB (U ψ), U ψ - PB (U ψ)⟫_ℂ = 0 := by
      have := hsa (U ψ) (U ψ - PB (U ψ))
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [this, map_sub, hid, sub_self, inner_zero_right]
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
    rw [add_sub_cancel] at this
    nlinarith [this]
  rw [hperp, hy]
  have hp0 : 0 ≤ p := le_trans (Finset.sum_nonneg fun j _ => by split_ifs <;> positivity) hp
  have : 0 ≤ 1 - ε := by linarith
  by_cases h1p : p ≤ 1
  · nlinarith [mul_nonneg hε0.le (sub_nonneg.mpr h1p), sq_nonneg ε,
      mul_le_mul_of_nonneg_left hsum (sq_nonneg (1 - ε))]
  · nlinarith [sq_nonneg (1 - ε)]

end TightPQRepetition.Main.Dev.C310

namespace TightPQRepetition.Main

theorem chk_corollary_3_10 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (PA PB : H →L[ℂ] H) (hA : IsHermitianProjector PA)
    (hB : IsHermitianProjector PB) (J : JordanDecomposition PA PB) (ε δ p : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (U : H →L[ℂ] H) (hU : IsRotationUnitary J ε δ U)
    (ψ : H) (hψ : ‖ψ‖ = 1) (hmem : PA ψ = ψ) (α : J.idx → ℂ)
    (hα : ψ = ∑ j, α j • J.v j)
    (hp : ∑ j, (if J.sv j < δ then ‖α j‖ ^ 2 else 0) ≤ p) :
    ‖U ψ - PB (U ψ)‖ ^ 2 ≤ p + 2 * ε :=
  Dev.C310.main PA PB hA hB J ε δ p hε0 hε1 hδ0 hδ1 U hU ψ hψ hmem α hα hp

end TightPQRepetition.Main
end

theorem solution : type_of% @TightPQRepetition.Main.chk_corollary_3_10 := @TightPQRepetition.Main.chk_corollary_3_10
