-- Prove2me | solution 1 for exists_unit_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:47:10.623134+00:00
-- url     : https://prove2.me/submissions/aecf11c4-e8f1-4ded-8269-873d8765b17d

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
theorem _root_.solution {V : Submodule ℂ E} [FiniteDimensional ℂ V] {n : ℕ}
    (hV : n < Module.finrank ℂ V) (v : Fin n → E) :
    ∃ z ∈ V, ‖z‖ = 1 ∧ ∀ i, ⟪v i, z⟫_ℂ = 0 := by
  let φ : V →ₗ[ℂ] (Fin n → ℂ) :=
    LinearMap.pi fun i => (innerₛₗ ℂ (v i)).comp V.subtype
  have hker : LinearMap.ker φ ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hV)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hw0' : (w : E) ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hnw : ‖(w : E)‖ ≠ 0 := norm_ne_zero_iff.2 hw0'
  refine ⟨((‖(w : E)‖⁻¹ : ℝ) : ℂ) • (w : E), V.smul_mem _ w.2, ?_, fun i => ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnw]
  · have := congrFun (LinearMap.mem_ker.1 hw) i
    simp only [φ, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, innerₛₗ_apply_apply, Pi.zero_apply] at this
    rw [inner_smul_right, this, mul_zero]
