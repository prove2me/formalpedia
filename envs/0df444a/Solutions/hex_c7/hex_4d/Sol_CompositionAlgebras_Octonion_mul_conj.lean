-- Prove2me | solution 1 for CompositionAlgebras.Octonion.mul_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:05:37.471845+00:00
-- url     : https://prove2.me/submissions/ca3c38bc-dc66-452e-8e9c-5ee652e0135d

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Theorems.hex_6d.hex_62.Thm_Octonion_ext
import Theorems.hex_90.hex_c4.Thm_Octonion_zero_coords
import Theorems.hex_15.hex_76.Thm_Octonion_add_coords
import Theorems.hex_cf.hex_56.Thm_Octonion_smul_coords
import Theorems.hex_81.hex_6e.Thm_Octonion_neg_coords
attribute [local ext] Octonion.ext
attribute [local simp] Octonion.zero_coords
attribute [local simp] Octonion.add_coords
attribute [local simp] Octonion.smul_coords
attribute [local simp] Octonion.neg_coords

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
set_option maxHeartbeats 400000
namespace Octonion
theorem _root_.solution (a : Octonion) :
    mul a (conj a) = norm_sq a • one := by
  ext i
  fin_cases i <;> simp [mul, conj, norm_sq, one, HSMul.hSMul, SMul.smul, Fin.sum_univ_eight] <;> ring
end Octonion
