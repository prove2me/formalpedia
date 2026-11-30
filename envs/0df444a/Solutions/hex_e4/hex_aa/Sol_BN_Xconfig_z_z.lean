-- Prove2me | solution 1 for BN.Xconfig_z_z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:39:01.597607+00:00
-- url     : https://prove2.me/submissions/d523be6a-3a67-41ac-a8ca-05a95e771e66

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_d6.hex_c5.Thm_BN_configVec_z
import Theorems.hex_a9.hex_fc.Thm_BN_Xconfig_apply
import Theorems.hex_11.hex_3d.Thm_BN_zVec_dot_zVec

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (i h : Fin k) :
    Xconfig s t ρ x (idxZ i) (idxZ h) =
      Real.sqrt (s i) * Real.sqrt (s h) * (1 + t i * t h) := by
  rw [Xconfig_apply, configVec_z, configVec_z, zVec_dot_zVec]
end BN
