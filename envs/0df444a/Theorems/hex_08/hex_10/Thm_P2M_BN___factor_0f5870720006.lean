-- Prove2me | Theorems.hex_08.hex_10.Thm_P2M_BN___factor_0f5870720006
-- name    : P2M_BN___factor_0f5870720006
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:10.475753+00:00
-- url     : https://prove2.me/theorems/0810e8b3-bc84-5797-b278-87b92048a222
-- title:
--   P2 M BN   factor 0f5870720006: P2 M BN   factor 0f5870720006
-- statement:
--   The P2 M BN   factor 0f5870720006 construction uses the P2 M BN   factor 0f5870720006 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L400-L415
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L400-L415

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

theorem P2M_BN___factor_0f5870720006 (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) (x y : ℝ) :
    U t q γ x ⬝ᵥ 𝒦 t q γ *ᵥ U t q γ y =
      N t q x * N t q y / (Δ t q * D2 t q) +
        2 * P t q x * P t q y / (a0 t q * D2 t q) +
          Z t q γ x * Z t q γ y / (γ * a0 t q * (γ + a0 t q)) := by sorry

alias «BN».«𝒦_factor» := P2M_BN___factor_0f5870720006
