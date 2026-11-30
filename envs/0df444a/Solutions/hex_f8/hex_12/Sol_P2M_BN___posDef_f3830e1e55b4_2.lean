-- Prove2me | solution 2 for P2M_BN___posDef_f3830e1e55b4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:55:51.328534+00:00
-- url     : https://prove2.me/submissions/0d9f51e8-efe3-4bba-b433-971f10d501aa

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Theorems.hex_41.hex_5b.Thm_BN_posSemidef_vecMulVec_self_fin3

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (hq : ∀ i, 0 < q i) : (𝒜 t q).PosDef := by
  unfold 𝒜
  refine PosDef.add_posSemidef PosDef.one ?_
  exact posSemidef_sum _ fun i _ ↦
    PosSemidef.smul (posSemidef_vecMulVec_self_fin3 (v (t i))) (hq i).le
end BN
