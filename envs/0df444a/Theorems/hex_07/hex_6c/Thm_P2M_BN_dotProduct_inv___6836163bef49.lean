-- Prove2me | Theorems.hex_07.hex_6c.Thm_P2M_BN_dotProduct_inv___6836163bef49
-- name    : P2M_BN_dotProduct_inv___6836163bef49
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:22:14.429877+00:00
-- url     : https://prove2.me/theorems/076c016e-623c-5201-8e08-b82dfa373646
-- title:
--   P2 M BN dot Product inv   6836163bef49: P2 M BN dot Product inv   6836163bef49
-- statement:
--   The P2 M BN dot Product inv   6836163bef49 construction uses the P2 M BN dot Product inv   6836163bef49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L294-L334
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L294-L334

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

theorem P2M_BN_dotProduct_inv___6836163bef49 (hq : ∀ i, 0 < q i) (z w : Fin 3 → ℝ) :
    z ⬝ᵥ (𝒜 t q)⁻¹ *ᵥ w =
      Δ t q * ((𝒜 t q)⁻¹ *ᵥ z) 2 * (Δ t q * ((𝒜 t q)⁻¹ *ᵥ w) 2) / (Δ t q * D2 t q) +
        (a0 t q * z 1 + Real.sqrt 2 * m t q 1 * z 0) *
            (a0 t q * w 1 + Real.sqrt 2 * m t q 1 * w 0) / (a0 t q * D2 t q) +
          z 0 * w 0 / a0 t q := by sorry

alias «BN».«dotProduct_inv_𝒜» := P2M_BN_dotProduct_inv___6836163bef49
