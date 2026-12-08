-- Prove2me | solution 3 for QEC.Coding.AlgebraicGeometry.AffinePlace.residueAlgebra_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:23:34.938544+00:00
-- url     : https://prove2.me/submissions/054c73b1-4dcf-4f23-9d3a-53d5eec2e838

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold residueAlgebra; try unfold algebraMap; try unfold residueField; first | rfl | ring | abel | norm_num | simp_all | grind)
