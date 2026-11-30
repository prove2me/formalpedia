-- Prove2me | solution 2 for P2M_BN___isUnit_a95a6e36eb65
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:04:50.575648+00:00
-- url     : https://prove2.me/submissions/07e9d474-97bd-4215-a333-83e2adf04d8b

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Theorems.hex_f8.hex_12.Thm_P2M_BN___posDef_f3830e1e55b4

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (hq : ∀ i, 0 < q i) : IsUnit (𝒜 t q) :=
  (𝒜_posDef t q hq).isUnit
end BN
