-- Prove2me | solution 2 for P2M_BN___pos_f07458b89e97
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:04:59.356197+00:00
-- url     : https://prove2.me/submissions/831f6da9-f73b-48f0-a0e4-5dc20ed1a62e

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
theorem _root_.solution (hq : ∀ i, 0 < q i) : 0 < Δ t q :=
  PosDef.det_pos (𝒜_posDef t q hq)
end BN
