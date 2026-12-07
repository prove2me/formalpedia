-- Prove2me | solution 2 for Newton.SuNAlgebra.jacobi_identity_alt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:15.492877+00:00
-- url     : https://prove2.me/submissions/aec238f5-e944-4f3a-8950-74a2c7b6c57b

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Definitions.hex_5b.hex_3c.Def_Newton_Gauge_LieAlgebra
set_option autoImplicit false
open Matrix
open Newton
variable {N : ℕ}
theorem solution (A B C : SuNAlgebra N) :
    ⁅A, ⁅B, C⁆⁆ = ⁅⁅A, B⁆, C⁆ + ⁅B, ⁅A, C⁆⁆ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
