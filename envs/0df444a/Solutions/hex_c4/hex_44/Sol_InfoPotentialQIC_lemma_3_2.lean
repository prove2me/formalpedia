-- Prove2me | solution 1 for InfoPotentialQIC.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:32:21.852298+00:00
-- url     : https://prove2.me/submissions/431e9500-8e89-4d18-8a94-cff589dcab8a

import Mathlib
import Definitions.hex_ff.hex_d9.Def_InfoPotentialQIC_Potential

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC.Aux32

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

/-- `N σ N† = 0`-type vanishing on `supp σ`: if `N = P N P` and `Tr(N σ N†) = 0` then `N = 0`. -/
theorem zero_of_trace {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ)
    (hσ : σ.PosSemidef) (N : Matrix ι ι ℂ) (hNP : N = suppProj σ * N * suppProj σ)
    (hT2 : (N * σ * Nᴴ).trace = 0) : N = 0 := by
  obtain ⟨hPh, hPP, ⟨G, hPG⟩, hPσ⟩ := suppProj_props σ hσ.1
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

/-- The real bilinear form `⟨X, Y⟩ = Re Tr(X† Y)`. -/
noncomputable def Bf {ι : Type} [Fintype ι] (X Y : Matrix ι ι ℂ) : ℝ := (Xᴴ * Y).trace.re

/-- The operator `M ↦ ρ M + u M σ` of eq. (1). -/
noncomputable def Af {ι : Type} [Fintype ι] (u : ℝ) (ρ σ M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ρ * M + (u : ℂ) • (M * σ)

section BfLemmas

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Bf_symm (X Y : Matrix ι ι ℂ) : Bf X Y = Bf Y X := by
  unfold Bf
  have h : (Yᴴ * X) = (Xᴴ * Y)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem Bf_add_left (X Y Z : Matrix ι ι ℂ) : Bf (X + Y) Z = Bf X Z + Bf Y Z := by
  unfold Bf
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

theorem Bf_add_right (X Y Z : Matrix ι ι ℂ) : Bf X (Y + Z) = Bf X Y + Bf X Z := by
  unfold Bf
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

theorem Af_add (u : ℝ) (ρ σ X Y : Matrix ι ι ℂ) : Af u ρ σ (X + Y) = Af u ρ σ X + Af u ρ σ Y := by
  unfold Af
  rw [Matrix.mul_add, Matrix.add_mul, smul_add]
  abel

theorem Bf_Af (u : ℝ) (ρ σ X Y : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    Bf X (Af u ρ σ Y) = Bf (Af u ρ σ X) Y := by
  unfold Bf Af
  rw [Matrix.mul_add, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add,
    Matrix.trace_add, Complex.add_re, Complex.add_re]
  congr 1
  · rw [Matrix.conjTranspose_mul, hρ.eq, Matrix.mul_assoc]
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hσ.eq, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, Complex.star_def,
      Complex.conj_ofReal]
    congr 2
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem Lvar_eq (u : ℝ) (ρ σ M : Matrix ι ι ℂ) :
    Lvar u ρ σ M = 2 * Bf M (ρ - σ) - Bf M (Af u ρ σ M) := by
  unfold Lvar Bf Af
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul]
  have h1 : (ρ * M * Mᴴ).trace = (Mᴴ * (ρ * M)).trace := by
    rw [Matrix.trace_mul_comm]
  have h2 : (σ * Mᴴ * M).trace = (Mᴴ * (M * σ)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h1, h2]
  ring

theorem Bf_Af_self (u : ℝ) (ρ σ D : Matrix ι ι ℂ) :
    Bf D (Af u ρ σ D) = (Dᴴ * ρ * D).trace.re + u * (D * σ * Dᴴ).trace.re := by
  unfold Bf Af
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul, ← Matrix.mul_assoc]
  congr 2
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem Lvar_expand (u : ℝ) (ρ σ M₀ D : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hM₀ : Af u ρ σ M₀ = ρ - σ) :
    Lvar u ρ σ (M₀ + D) = Lvar u ρ σ M₀ - Bf D (Af u ρ σ D) := by
  rw [Lvar_eq, Lvar_eq, Af_add, hM₀, Bf_add_left, Bf_add_left, Bf_add_right, Bf_add_right]
  have e1 : Bf M₀ (Af u ρ σ D) = Bf D (ρ - σ) := by
    rw [Bf_Af u ρ σ M₀ D hρ hσ, hM₀, Bf_symm]
  rw [e1]
  ring

end BfLemmas

/-- Part 1 of Lemma 3.2. -/
theorem part1 {ι : Type} [Fintype ι] [DecidableEq ι] (u : ℝ) (hu : 0 < u)
    (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : SuppLE ρ σ) :
    (IsGreatest {L : ℝ | ∃ M : Matrix ι ι ℂ, M = suppProj σ * M * suppProj σ ∧ L = Lvar u ρ σ M}
        (Fu u ρ σ) ∧
      fuSolution u ρ σ = suppProj σ * fuSolution u ρ σ * suppProj σ ∧
      ρ * fuSolution u ρ σ + (u : ℂ) • (fuSolution u ρ σ * σ) = ρ - σ ∧
      Lvar u ρ σ (fuSolution u ρ σ) = Fu u ρ σ ∧
      ∀ M : Matrix ι ι ℂ, M = suppProj σ * M * suppProj σ → Lvar u ρ σ M = Fu u ρ σ →
        M = fuSolution u ρ σ) := by
  obtain ⟨hPh, hPP, ⟨G, hPG⟩, hPσ⟩ := suppProj_props σ hσ.1
  have hex := fuSolution_exists u hu ρ σ hρ hσ
  have hsol : IsFuSolution u ρ σ (fuSolution u ρ σ) := by
    unfold fuSolution
    rw [dif_pos hex]
    exact hex.choose_spec
  set P := suppProj σ with hP
  set M₀ := fuSolution u ρ σ with hM₀def
  -- `P ρ = ρ` from the support condition
  have hPρ : P * ρ = ρ := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy⟩ := hsupp (LinearMap.mem_range_self (Matrix.toLin' ρ) x)
    simp only [Matrix.toLin'_apply] at hy ⊢
    rw [← Matrix.mulVec_mulVec, ← hy, Matrix.mulVec_mulVec, hPσ]
  have hρP : ρ * P = ρ := by
    have := congrArg Matrix.conjTranspose hPρ
    rw [Matrix.conjTranspose_mul, hρ.1.eq, hPh] at this
    exact this
  have hσP : σ * P = σ := by
    have := congrArg Matrix.conjTranspose hPσ
    rw [Matrix.conjTranspose_mul, hσ.1.eq, hPh] at this
    exact this
  have hM₀P : M₀ * P = M₀ := by
    conv_lhs => rw [hsol.1]
    rw [Matrix.mul_assoc, hPP]
    exact hsol.1.symm
  have hPM₀ : P * M₀ = M₀ := by
    conv_lhs => rw [hsol.1]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
    exact hsol.1.symm
  -- the exact equation
  have heq : ρ * M₀ + (u : ℂ) • (M₀ * σ) = ρ - σ := by
    have h2 := hsol.2
    have eL : P * (ρ * M₀ + (u : ℂ) • (M₀ * σ)) * P = ρ * M₀ + (u : ℂ) • (M₀ * σ) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [← Matrix.mul_assoc, hPρ, Matrix.mul_assoc, hM₀P, ← Matrix.mul_assoc P M₀ σ, hPM₀,
        Matrix.mul_assoc, hσP]
    have eR : P * (ρ - σ) * P = ρ - σ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hPρ, hPσ, hρP, hσP]
    rw [eL, eR] at h2
    exact h2
  have hAf : Af u ρ σ M₀ = ρ - σ := heq
  -- `L(M₀) = F_u`
  have hLF : Lvar u ρ σ M₀ = Fu u ρ σ := by
    rw [Lvar_eq, hAf]
    unfold Fu
    rw [← hM₀def]
    have : (((ρ - σ)ᴴ * M₀).trace).re = Bf M₀ (ρ - σ) := by
      rw [Bf_symm]; rfl
    rw [this]
    ring
  -- the quadratic gap
  have hgap : ∀ M : Matrix ι ι ℂ, Lvar u ρ σ M = Fu u ρ σ - Bf (M - M₀) (Af u ρ σ (M - M₀)) := by
    intro M
    have := Lvar_expand u ρ σ M₀ (M - M₀) hρ.1 hσ.1 hAf
    rw [add_sub_cancel] at this
    rw [this, hLF]
  have hnn : ∀ D : Matrix ι ι ℂ, 0 ≤ Bf D (Af u ρ σ D) := by
    intro D
    rw [Bf_Af_self]
    have h1 := (Complex.nonneg_iff.mp (hρ.conjTranspose_mul_mul_same D).trace_nonneg).1
    have h2 := (Complex.nonneg_iff.mp (hσ.mul_mul_conjTranspose_same D).trace_nonneg).1
    positivity
  refine ⟨⟨⟨M₀, hsol.1, hLF.symm⟩, ?_⟩, hsol.1, heq, hLF, ?_⟩
  · rintro L ⟨M, hM, rfl⟩
    rw [hgap M]
    linarith [hnn (M - M₀)]
  · intro M hM hLM
    have h0 : Bf (M - M₀) (Af u ρ σ (M - M₀)) = 0 := by
      rw [hgap M] at hLM
      linarith
    rw [Bf_Af_self] at h0
    set D := M - M₀ with hD
    have h1 := Complex.nonneg_iff.mp (hρ.conjTranspose_mul_mul_same D).trace_nonneg
    have h2 := Complex.nonneg_iff.mp (hσ.mul_mul_conjTranspose_same D).trace_nonneg
    have hT : (D * σ * Dᴴ).trace = 0 := by
      apply Complex.ext
      · simp only [Complex.zero_re]
        nlinarith
      · simp only [Complex.zero_im]
        exact h2.2.symm
    have hDP : D = P * D * P := by
      rw [hD, Matrix.mul_sub, Matrix.sub_mul, ← hM, ← hsol.1]
    have := zero_of_trace σ hσ D hDP hT
    exact (sub_eq_zero.mp this)

/-- The partial trace as a sum of compressions. -/
theorem ptraceL_eq_sum {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    ptraceL ρ = ∑ a : A,
      (Matrix.of fun (x : A × B) (b : B) => if x = (a, b) then (1 : ℂ) else 0)ᴴ * ρ *
        (Matrix.of fun (x : A × B) (b : B) => if x = (a, b) then (1 : ℂ) else 0) := by
  ext b b'
  simp only [ptraceL, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp [apply_ite star, ite_mul, mul_ite, Finset.sum_ite_eq']

theorem ptraceL_posSemidef {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) : (ptraceL ρ).PosSemidef := by
  rw [ptraceL_eq_sum]
  exact Matrix.posSemidef_sum _ (fun a _ => hρ.conjTranspose_mul_mul_same _)

theorem ptraceL_conj {T K K' : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    [Fintype K'] [DecidableEq K'] (UK : Matrix K' K ℂ) (ρ : Matrix (T × K) (T × K) ℂ) :
    ptraceL (((1 : Matrix T T ℂ) ⊗ₖ UK) * ρ * ((1 : Matrix T T ℂ) ⊗ₖ UK)ᴴ) =
      UK * ptraceL ρ * UKᴴ := by
  have hE : ∀ a : T, ((1 : Matrix T T ℂ) ⊗ₖ UK)ᴴ *
      (Matrix.of fun (x : T × K') (b : K') => if x = (a, b) then (1 : ℂ) else 0) =
      (Matrix.of fun (x : T × K) (b : K) => if x = (a, b) then (1 : ℂ) else 0) * UKᴴ := by
    intro a
    ext ⟨s, j⟩ k
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.conjTranspose_apply,
      Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    simp only [Prod.mk.injEq]
    by_cases hs : s = a
    · subst hs
      simp
    · simp [hs, Ne.symm hs]
  rw [ptraceL_eq_sum, ptraceL_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  set E' : Matrix (T × K') K' ℂ :=
    Matrix.of fun (x : T × K') (b : K') => if x = (a, b) then (1 : ℂ) else 0 with hE'
  set E : Matrix (T × K) K ℂ :=
    Matrix.of fun (x : T × K) (b : K) => if x = (a, b) then (1 : ℂ) else 0 with hEdef
  calc E'ᴴ * (((1 : Matrix T T ℂ) ⊗ₖ UK) * ρ * ((1 : Matrix T T ℂ) ⊗ₖ UK)ᴴ) * E'
      = (((1 : Matrix T T ℂ) ⊗ₖ UK)ᴴ * E')ᴴ * ρ * (((1 : Matrix T T ℂ) ⊗ₖ UK)ᴴ * E') := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
    _ = (E * UKᴴ)ᴴ * ρ * (E * UKᴴ) := by rw [hE a]
    _ = UK * (Eᴴ * ρ * E) * UKᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]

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

theorem trace_ptraceL {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z : Matrix (A × B) (A × B) ℂ) : (ptraceL Z).trace = Z.trace := by
  simp only [Matrix.trace, Matrix.diag, ptraceL, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- Part 2 of Lemma 3.2: the information potential as an integral of suprema. -/
theorem part2 (T K : Type) [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    (α : Matrix T T ℂ) (hα : IsPosDefDensity α) (ω : Matrix (T × K) (T × K) ℂ)
    (hω : IsDensity ω) :
    infoPotential α ω =
      ∫ v in (1 : ℝ)..2, sSup {L : ℝ | ∃ M : Matrix (T × K) (T × K) ℂ,
        M = ((1 : Matrix T T ℂ) ⊗ₖ suppProj (ptraceL ω)) * M *
          ((1 : Matrix T T ℂ) ⊗ₖ suppProj (ptraceL ω)) ∧
        L = Lvar v ω (α ⊗ₖ ptraceL ω) M} := by
  set X := ptraceL ω with hX
  have hXpsd : X.PosSemidef := ptraceL_posSemidef ω hω.1
  obtain ⟨hSh, hSS, ⟨GX, hSG⟩, hSX⟩ := suppProj_props X hXpsd.1
  set S := suppProj X with hS
  have hαpsd : α.PosSemidef := hα.1.posSemidef
  have hσ : (α ⊗ₖ X).PosSemidef := Matrix.PosSemidef.kronecker hαpsd hXpsd
  have hαunit : IsUnit α.det := (Matrix.isUnit_iff_isUnit_det α).mp hα.1.isUnit
  -- the support projection of `α ⊗ X`
  have hsupp_eq : suppProj (α ⊗ₖ X) = (1 : Matrix T T ℂ) ⊗ₖ S := by
    apply suppProj_eq_of _ _ hσ.1
    · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hSh]
    · rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hSX]
    · refine ⟨α⁻¹ ⊗ₖ GX, ?_⟩
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv α hαunit, ← hSG]
  -- the support condition
  have hQω : ((1 : Matrix T T ℂ) ⊗ₖ S) * ω = ω := by
    set W : Matrix (T × K) (T × K) ℂ := (1 : Matrix T T ℂ) ⊗ₖ (1 - S) with hW
    have hWh : Wᴴ = W := by
      rw [hW, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, hSh]
    have hRX : (1 - S) * X = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hSX, sub_self]
    have hZ : W * ω * Wᴴ = 0 := by
      have hZpsd : (W * ω * Wᴴ).PosSemidef := hω.1.mul_mul_conjTranspose_same W
      apply hZpsd.trace_eq_zero_iff.mp
      rw [← trace_ptraceL, hW, ptraceL_conj, ← hX, hRX, Matrix.zero_mul, Matrix.trace_zero]
    have hωW : ω * Wᴴ = 0 := mul_conjTranspose_eq_zero ω W hω.1 hZ
    rw [hWh] at hωW
    have hsplit : ω = ω * ((1 : Matrix T T ℂ) ⊗ₖ S) + ω * W := by
      rw [← Matrix.mul_add, hW, ← Matrix.kronecker_add, add_sub_cancel, Matrix.one_kronecker_one,
        Matrix.mul_one]
    rw [hωW, add_zero] at hsplit
    have := congrArg Matrix.conjTranspose hsplit
    rw [Matrix.conjTranspose_mul, hω.1.1.eq, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, hSh] at this
    exact this.symm
  have hsuppLE : SuppLE ω (α ⊗ₖ X) := by
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    refine ⟨(α⁻¹ ⊗ₖ GX) *ᵥ (ω *ᵥ x), ?_⟩
    simp only [Matrix.toLin'_apply]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv α hαunit, ← hSG]
    conv_rhs => rw [← hQω]
    rw [Matrix.mulVec_mulVec]
  -- conclude pointwise in `v`
  unfold infoPotential
  apply intervalIntegral.integral_congr
  intro v hv
  have hv1 : 1 ≤ v := by
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hv
    exact hv.1
  have h1 := (part1 v (by linarith) ω (α ⊗ₖ X) hω.1 hσ hsuppLE).1
  rw [hsupp_eq] at h1
  exact (h1.csSup_eq).symm

end InfoPotentialQIC.Aux32

open InfoPotentialQIC InfoPotentialQIC.Aux32 in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (u : ℝ) (hu : 0 < u)
    (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hsupp : SuppLE ρ σ) :
    (IsGreatest {L : ℝ | ∃ M : Matrix ι ι ℂ, M = suppProj σ * M * suppProj σ ∧ L = Lvar u ρ σ M}
        (Fu u ρ σ) ∧
      fuSolution u ρ σ = suppProj σ * fuSolution u ρ σ * suppProj σ ∧
      ρ * fuSolution u ρ σ + (u : ℂ) • (fuSolution u ρ σ * σ) = ρ - σ ∧
      Lvar u ρ σ (fuSolution u ρ σ) = Fu u ρ σ ∧
      ∀ M : Matrix ι ι ℂ, M = suppProj σ * M * suppProj σ → Lvar u ρ σ M = Fu u ρ σ →
        M = fuSolution u ρ σ) ∧
    ∀ (T K : Type) [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
      (α : Matrix T T ℂ), IsPosDefDensity α → ∀ ω : Matrix (T × K) (T × K) ℂ, IsDensity ω →
      infoPotential α ω =
        ∫ v in (1 : ℝ)..2, sSup {L : ℝ | ∃ M : Matrix (T × K) (T × K) ℂ,
          M = ((1 : Matrix T T ℂ) ⊗ₖ suppProj (ptraceL ω)) * M *
            ((1 : Matrix T T ℂ) ⊗ₖ suppProj (ptraceL ω)) ∧
          L = Lvar v ω (α ⊗ₖ ptraceL ω) M} :=
  ⟨part1 u hu ρ σ hρ hσ hsupp, fun T K _ _ _ _ α hα ω hω => part2 T K α hα ω hω⟩
