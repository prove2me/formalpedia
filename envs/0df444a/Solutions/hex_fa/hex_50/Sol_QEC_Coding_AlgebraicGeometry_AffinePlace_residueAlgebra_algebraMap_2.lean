-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.AffinePlace.residueAlgebra_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:34:01.331313+00:00
-- url     : https://prove2.me/submissions/ae41a21d-f87d-42c2-bdaf-3dc9fefc86e2

import Definitions.hex_57.hex_24.Def_QEC_Coding_AlgebraicGeometry_Places_AffinePlace
import Definitions.hex_dc.hex_24.Def_QEC_Coding_AlgebraicGeometry_Places_AffineResidue
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open scoped Polynomial RatFunc WithZero
open QEC.Coding.AlgebraicGeometry.AffinePlace
variable (k F : Type*)
variable [Field k] [Finite k] [Field F]
variable [Algebra k[X] F] [Algebra k⟮X⟯ F]
variable [IsScalarTower k[X] k⟮X⟯ F]
variable [_root_.FunctionField k F]
variable [Algebra.IsSeparable k⟮X⟯ F]
theorem solution (P : carrier k F) :
    letI : Algebra k (residueField k F P) := residueAlgebra k F P
    algebraMap k (residueField k F P) = constantsToResidue k F P := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
