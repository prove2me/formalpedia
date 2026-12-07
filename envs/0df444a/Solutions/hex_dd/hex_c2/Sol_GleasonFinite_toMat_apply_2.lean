-- Prove2me | solution 2 for GleasonFinite.toMat_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:49:07.630312+00:00
-- url     : https://prove2.me/submissions/51e75ba2-0698-4a6e-9d0e-1eaf85d37bfd

module
public import Definitions.hex_59.hex_be.Def_GleasonFinite_Defs
public import Definitions.hex_27.hex_c1.Def_GleasonFinite_Gleason_Core
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Definitions.hex_40.hex_83.Def_GleasonFinite_Bridge
set_option autoImplicit false
@[expose] public section
public section
open LeanEval.Analysis Module
open scoped ComplexOrder
open GleasonFinite
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]
theorem solution (A : H →L[ℂ] H) :
    toMat A = LinearMap.toMatrix (stdOrthonormalBasis ℂ H).toBasis
      (stdOrthonormalBasis ℂ H).toBasis (A : H →ₗ[ℂ] H) := by 
  rfl
