-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.sdd_congr
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T17:15:51.038506+00:00
-- url     : https://prove2.me/submissions/8c87b82d-e0db-419b-b6a7-7697ae377ed5

import Definitions.hex_cb.hex_a3.Def_ReciprocityTheory_SemistableReduction_SemiDegSt
import Definitions.hex_4d.hex_75.Def_ReciprocityTheory_SemistableReduction_SemiDegDA
import Theorems.hex_57.hex_47.Thm_ReciprocityTheory_MultiplicativeHeights_sdd_quad_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open Matrix NumberField
open scoped ComplexOrder MatrixOrder
namespace ReciprocityTheory.MultiplicativeHeights
theorem _root_.solution {n : ℕ} (B X : Matrix (Fin n) (Fin n) ℂ) (hu : IsUnit B.det) :
    X = Bᴴ * ((B⁻¹)ᴴ * X * B⁻¹) * B ∧
    ∀ w : Fin n → ℂ, star w ⬝ᵥ (((B⁻¹)ᴴ * X * B⁻¹) *ᵥ w) =
      star (B⁻¹ *ᵥ w) ⬝ᵥ (X *ᵥ (B⁻¹ *ᵥ w)) := by
  refine ⟨?_, fun w => sdd_quad_conj B⁻¹ X w⟩
  have h1 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hu
  have h2 : Bᴴ * (B⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  calc X = (Bᴴ * (B⁻¹)ᴴ) * X * (B⁻¹ * B) := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]
end ReciprocityTheory.MultiplicativeHeights
