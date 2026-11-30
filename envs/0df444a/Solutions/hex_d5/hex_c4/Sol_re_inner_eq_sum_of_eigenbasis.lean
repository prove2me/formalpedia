-- Prove2me | solution 1 for re_inner_eq_sum_of_eigenbasis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:00:50.495133+00:00
-- url     : https://prove2.me/submissions/2717ae4b-5e7c-4125-a27c-4b72e197eafe

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
omit [FiniteDimensional ℂ F]
theorem _root_.solution {T : F →ₗ[ℂ] F} (hT : T.IsSymmetric) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℂ F) (ν : ι → ℝ)
    (hb : ∀ i, T (b i) = (ν i : ℂ) • b i) (x : F) :
    RCLike.re ⟪x, T x⟫_ℂ = ∑ i, ν i * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
  rw [← b.sum_inner_mul_inner x (T x), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ⟪b i, T x⟫_ℂ = (ν i : ℂ) * ⟪b i, x⟫_ℂ := by
    rw [← hT, hb, inner_smul_left]; simp
  rw [h1, ← inner_conj_symm x (b i)]
  have : (starRingEnd ℂ) ⟪b i, x⟫_ℂ * ((ν i : ℂ) * ⟪b i, x⟫_ℂ) =
      ((ν i * ‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, RCLike.conj_mul, Complex.ofReal_mul, Complex.ofReal_pow]; rfl
  rw [this]; exact Complex.ofReal_re _
