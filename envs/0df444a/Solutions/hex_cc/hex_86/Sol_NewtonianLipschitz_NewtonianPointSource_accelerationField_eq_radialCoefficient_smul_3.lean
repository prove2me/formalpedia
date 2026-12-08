-- Prove2me | solution 3 for NewtonianLipschitz.NewtonianPointSource.accelerationField_eq_radialCoefficient_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:53:20.06272+00:00
-- url     : https://prove2.me/submissions/9dbf2a9c-6222-4314-b40e-0d7c9eaa3dad

module
public import Definitions.hex_53.hex_33.Def_NewtonianLipschitz_Smoothness
public import Definitions.hex_fc.hex_33.Def_NewtonianLipschitz_Norms
public import Definitions.hex_77.hex_39.Def_NewtonianLipschitz_Derivative
set_option autoImplicit true
@[expose] public section
public section
open scoped NNReal Topology InnerProductSpace
open NewtonianLipschitz
theorem solution
    (c : NewtonianPointSource) (x : Vec3) :
    c.accelerationField x = c.radialCoefficient x • x := by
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
  | (try unfold c.accelerationField; try unfold c.radialCoefficient; first | rfl | ring | abel | norm_num | simp_all | grind)
