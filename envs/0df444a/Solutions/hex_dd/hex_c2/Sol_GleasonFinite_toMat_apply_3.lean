-- Prove2me | solution 3 for GleasonFinite.toMat_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:43:24.175898+00:00
-- url     : https://prove2.me/submissions/897275ce-aa27-49fe-b66d-b6634e0dde9c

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
