-- Prove2me | solution 2 for NewtonianLipschitz.NewtonianPointSource.accelerationField_eq_radialCoefficient_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:07:28.563414+00:00
-- url     : https://prove2.me/submissions/db33603e-b27d-4885-9884-065d4bb4f272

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
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
