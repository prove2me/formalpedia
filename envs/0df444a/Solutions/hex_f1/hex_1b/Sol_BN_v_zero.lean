-- Prove2me | solution 1 for BN.v_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:06:28.663364+00:00
-- url     : https://prove2.me/submissions/3c2fe981-8dc8-44ce-9f63-1d3ea6d5f349

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
namespace BN
theorem _root_.solution (s : ℝ) : v s 0 = 1 := by simp [v]
end BN
