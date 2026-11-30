-- Prove2me | solution 1 for P2M_BN___two_two_b051ff78f42f
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:13:16.088128+00:00
-- url     : https://prove2.me/submissions/7c255c29-8f06-47f4-bc13-9bdca9740788

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_b7.hex_89.Thm_P2M_BN_inv___two_two_f1bdba7b7460
import Theorems.hex_0d.hex_f1.Thm_BN_mulVec_vecMulVec_self
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_ba.hex_c9.Thm_P2M_BN___shermanMorrison_3dab8e7e1a44
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero



set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) :
    𝒦 t q γ 2 2 = D2 t q / Δ t q := by
  have he : Pi.single 0 (1 : ℝ) ⬝ᵥ Pi.single (2 : Fin 3) 1 = 0 := by simp
  have hvec :
      𝒦 t q γ *ᵥ Pi.single (2 : Fin 3) 1 =
        (𝒜 t q)⁻¹ *ᵥ Pi.single (2 : Fin 3) 1 := by
    rw [𝒦_shermanMorrison t q γ hq hγ, sub_mulVec, smul_mulVec, mulVec_vecMulVec_self]
    simp [he]
  calc
    𝒦 t q γ 2 2
        = (𝒦 t q γ *ᵥ Pi.single (2 : Fin 3) 1) 2 := by
          rw [mulVec_single_one, col_apply]
    _ = ((𝒜 t q)⁻¹ *ᵥ Pi.single (2 : Fin 3) 1) 2 :=
          congrArg (fun v : Fin 3 → ℝ ↦ v 2) hvec
    _ = (𝒜 t q)⁻¹ 2 2 := by
          rw [mulVec_single_one, col_apply]
    _ = D2 t q / Δ t q := inv_𝒜_two_two t q hq
end BN
