-- Prove2me | solution 1 for quad_upper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:52.761685+00:00
-- url     : https://prove2.me/submissions/f1b434cc-bc96-4bbe-b99a-d753ab2fc18c

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_9a.hex_81.Thm_quad_lower

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}
omit [FiniteDimensional ℂ F]
theorem _root_.solution {T₀ D R : F →L[ℂ] F} (hT₀ : (T₀ : F →ₗ[ℂ] F).IsSymmetric)
    (u : OrthonormalBasis (Fin n) ℂ F) (ν : Fin n → ℝ) (hu1 : ∀ j, T₀ (u j) = (ν j : ℂ) • u j)
    (Z : Finset (Fin n)) {νk dk g h δ : ℝ} (hg : 0 < g) (hh : 0 ≤ h) (hR : ‖R‖ ≤ δ * h)
    (hZν : ∀ j ∈ Z, ν j = νk) (hZoff : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → ⟪u i, D (u j)⟫_ℂ = 0)
    (hZd : ∀ j ∈ Z, RCLike.re ⟪u j, D (u j)⟫_ℂ ≤ dk) (x : F)
    (hx : ∀ j ∉ Z, ⟪u j, x⟫_ℂ ≠ 0 → ν j ≤ νk - g) :
    RCLike.re ⟪x, (T₀ + (h : ℂ) • D + R) x⟫_ℂ ≤
      (νk + h * dk + δ * h + h ^ 2 * (|dk| + 3 * ‖D‖) ^ 2 / (4 * g)) * ‖x‖ ^ 2 := by
  have hT' : ((-T₀ : F →L[ℂ] F) : F →ₗ[ℂ] F).IsSymmetric := by
    intro a b
    have := hT₀ a b
    simp only [ContinuousLinearMap.coe_coe] at this
    simp [inner_neg_left, inner_neg_right, this]
  have key := quad_lower (D := -D) (R := -R) hT' u (fun j => -ν j)
    (fun j => by simp [hu1 j, neg_smul]) Z (νk := -νk) (dk := -dk) (δ := δ) hg hh
    (by rwa [norm_neg]) (fun j hj => by simp [hZν j hj])
    (fun i hi j hj hij => by simp [hZoff i hi j hj hij])
    (fun j hj => by simp only [ContinuousLinearMap.neg_apply, inner_neg_right, map_neg]
                    linarith [hZd j hj]) x
    (fun j hj hc => by have := hx j hj hc; linarith)
  have e : (-T₀ + (h : ℂ) • -D + -R : F →L[ℂ] F) = -(T₀ + (h : ℂ) • D + R) := by
    rw [smul_neg]; abel
  rw [e, ContinuousLinearMap.neg_apply, inner_neg_right, map_neg, norm_neg, abs_neg] at key
  linarith
