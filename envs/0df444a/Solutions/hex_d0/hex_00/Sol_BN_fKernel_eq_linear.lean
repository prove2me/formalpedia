-- Prove2me | solution 1 for BN.fKernel_eq_linear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:16:48.506911+00:00
-- url     : https://prove2.me/submissions/e1741ef9-8f29-4e6b-8093-391a5f78f7d7

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N

set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution {x t : ℝ} (hxt : x ≤ t) :
    fKernel x t = 2 * x * t - x ^ 2 := by
  unfold fKernel
  have : max (t - x) 0 = t - x := max_eq_left (sub_nonneg.mpr hxt)
  rw [this]
  ring
end BN
