-- Prove2me | solution 1 for P2M_Spinor_Cl03QuaternionProd_pMinus_mul___66dc0486bdaf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:01:17.750018+00:00
-- url     : https://prove2.me/submissions/14ff431a-6c04-417e-990d-85391ef88749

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
namespace Spinor.Cl03QuaternionProd
theorem _root_.solution : pMinus * ω = -pMinus := by
  show ((2⁻¹ : ℝ) • (1 - ω)) * ω = -((2⁻¹ : ℝ) • (1 - ω))
  rw [Algebra.smul_mul_assoc, sub_mul, one_mul, show ω * ω = 1 from ω_sq,
      ← smul_neg, neg_sub]
end Spinor.Cl03QuaternionProd
