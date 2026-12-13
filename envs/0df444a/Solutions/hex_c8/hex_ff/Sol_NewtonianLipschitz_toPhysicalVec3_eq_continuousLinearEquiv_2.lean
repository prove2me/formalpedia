-- Prove2me | solution 2 for NewtonianLipschitz.toPhysicalVec3_eq_continuousLinearEquiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:32.310343+00:00
-- url     : https://prove2.me/submissions/995348c2-7173-4da5-a901-199ba0518184

module
public import Mathlib
public import Definitions.hex_8a.hex_be.Def_NewtonianLipschitz_Basic
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution (q : Vec3) :
    toPhysicalVec3 q =
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm) q := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold symm; first | fun_prop | continuity | measurability | simp_all | aesop)
