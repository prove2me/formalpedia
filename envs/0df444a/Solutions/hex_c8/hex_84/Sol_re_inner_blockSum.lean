-- Prove2me | solution 1 for re_inner_blockSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:14:30.899728+00:00
-- url     : https://prove2.me/submissions/4c3aa8ba-36c9-4072-b025-3ac33ce83779

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}
omit [FiniteDimensional ℂ F]
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] (u : OrthonormalBasis ι ℂ F)
    (D : F →L[ℂ] F) (Z : Finset ι) (c : ι → ℂ)
    (hoff : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → ⟪u i, D (u j)⟫_ℂ = 0) :
    RCLike.re ⟪∑ i ∈ Z, c i • u i, D (∑ i ∈ Z, c i • u i)⟫_ℂ =
      ∑ i ∈ Z, ‖c i‖ ^ 2 * RCLike.re ⟪u i, D (u i)⟫_ℂ := by
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i (fun j hj hji => by rw [hoff j hj i hi hji]; simp)
    (fun h => absurd hi h)]
  rw [← mul_assoc, mul_comm (c i), RCLike.conj_mul]
  simp [← Complex.ofReal_pow]
