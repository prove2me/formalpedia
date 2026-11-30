-- Prove2me | solution 1 for P2M_Octonion_mul_add__effb73c1c396
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:06:36.773739+00:00
-- url     : https://prove2.me/submissions/bd624a00-1c50-491c-a242-876219cf2321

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
set_option maxHeartbeats 800000
namespace Octonion
theorem _root_.solution (a b c : Octonion) : mul a (b + c) = mul a b + mul a c := by
  ext i; fin_cases i <;> simp [mul, add_coords, Fin.isValue] <;> ring
end Octonion
