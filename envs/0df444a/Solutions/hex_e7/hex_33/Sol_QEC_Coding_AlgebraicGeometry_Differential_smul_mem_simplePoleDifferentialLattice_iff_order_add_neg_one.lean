-- Prove2me | solution 1 for QEC.Coding.AlgebraicGeometry.Differential.smul_mem_simplePoleDifferentialLattice_iff_order_add_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T18:34:43.138366+00:00
-- url     : https://prove2.me/submissions/d7e770ad-cc4c-4db5-8f41-4aad8f2c41a0

import Definitions.hex_8c.hex_7a.Def_QEC_Coding_AlgebraicGeometry_Differentials_LocalDifferentialOrder
import Definitions.hex_91.hex_e3.Def_QEC_Coding_AlgebraicGeometry_Residues_Local_Residue
import Definitions.hex_9e.hex_c0.Def_QEC_Coding_AlgebraicGeometry_Residues_Local_ResidueProduct
import Theorems.hex_3e.hex_42.Thm_QEC_Coding_AlgebraicGeometry_Differential_differentialOrder_smul
import Theorems.hex_e7.hex_00.Thm_QEC_Coding_AlgebraicGeometry_Differential_mem_simplePoleDifferentialLattice_iff_differentialOrder_neg_one


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open scoped Polynomial RatFunc
open QEC.Coding.AlgebraicGeometry.Differential
open FunctionFieldDifferential
variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
variable [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
variable [Algebra.IsSeparable (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
namespace QEC.Coding.AlgebraicGeometry.Differential
theorem _root_.solution
    (P : GlobalPlace k F) (f : F) (hf : f ≠ 0)
    (omega : Differential k F) (homega : omega ≠ 0) :
    f • omega ∈ simplePoleDifferentialLattice P ↔
      -1 ≤ P.order f + differentialOrder (k := k) (F := F) P omega homega := by
  rw [mem_simplePoleDifferentialLattice_iff_differentialOrder_neg_one
    (k := k) (F := F) P (f • omega) (smul_ne_zero hf homega)]
  rw [differentialOrder_smul (k := k) (F := F) P f hf omega homega]
end QEC.Coding.AlgebraicGeometry.Differential
