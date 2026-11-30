-- Prove2me | Theorems.hex_24.hex_38.Thm_P2M_BN___bilinear_cde96c5c2956
-- name    : P2M_BN___bilinear_cde96c5c2956
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:22:46.892292+00:00
-- url     : https://prove2.me/theorems/2438f510-dae7-5801-bd68-328df710ca8d
-- title:
--   P2 M BN   bilinear cde96c5c2956: P2 M BN   bilinear cde96c5c2956
-- statement:
--   The P2 M BN   bilinear cde96c5c2956 construction uses the P2 M BN   bilinear cde96c5c2956 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L348-L358
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L348-L358

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem P2M_BN___bilinear_cde96c5c2956 (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) (z w : Fin 3 → ℝ) :
    z ⬝ᵥ 𝒦 t q γ *ᵥ w =
      Δ t q * ((𝒜 t q)⁻¹ *ᵥ z) 2 * (Δ t q * ((𝒜 t q)⁻¹ *ᵥ w) 2) / (Δ t q * D2 t q) +
        (a0 t q * z 1 + Real.sqrt 2 * m t q 1 * z 0) *
            (a0 t q * w 1 + Real.sqrt 2 * m t q 1 * w 0) / (a0 t q * D2 t q) +
          γ * z 0 * w 0 / (a0 t q * (γ + a0 t q)) := by sorry

alias «BN».«𝒦_bilinear» := P2M_BN___bilinear_cde96c5c2956
