-- Prove2me | Theorems.hex_09.hex_f4.Thm_LinearMap_singularCourantFischerMinMax_one
-- name    : LinearMap.singularCourantFischerMinMax_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:46:02.001121+00:00
-- url     : https://prove2.me/theorems/09f4b4b9-713b-5e45-803a-4cbc9a871567
-- title:
--   Linear Map: singular Courant Fischer Min Max one
-- statement:
--   One-dimensional endpoint of the singular `min_dim max` quantity: minimizing over lines is the
--   global singular-quotient infimum.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L682-L717
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L682-L717

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.singularCourantFischerMinMax_one [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] F) :
    singularCourantFischerMinMax T 1 =
      ⨅ x : { x : E // x ≠ 0 }, singularQuotient T x := by sorry
