-- Prove2me | Theorems.hex_3c.hex_25.Thm_Spinor_Cl03QuaternionProd_e1_e3_e1
-- name    : Spinor.Cl03QuaternionProd.e1_e3_e1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T09:26:07.674395+00:00
-- url     : https://prove2.me/theorems/3c25a51c-a177-5a30-b4df-fdfbb849f620
-- title:
--   Cl03 Quaternion Prod: e1 e3 e1
-- statement:
--   `e₁ e₃ e₁ = e₃`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Cl03QuaternionProd.lean#L173-L174
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Cl03QuaternionProd.lean#L173-L174

import Definitions.hex_80.hex_38.Def_Spinor_LowDimensional
import Mathlib.Algebra.QuaternionBasis
import Definitions.hex_e6.hex_8e.Def_Spinor_Cl03QuaternionProd
set_option autoImplicit false
open Spinor
open Spinor.Cl03QuaternionProd
noncomputable section
open scoped Quaternion
open CliffordAlgebra
local notation "H" => ℍ[ℝ, (-1 : ℝ), 0, (-1 : ℝ)]

theorem Spinor.Cl03QuaternionProd.e1_e3_e1 : e1 * e3 * e1 = e3 := by sorry
