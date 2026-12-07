-- Prove2me | solution 2 for NewtonianLipschitz.NewtonianPointSource.unitAxis_gravitationalParameter_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:51:55.901617+00:00
-- url     : https://prove2.me/submissions/3e4b6d7b-9235-4ca2-83bc-6444f258c5e5

module
public import Definitions.hex_8a.hex_be.Def_NewtonianLipschitz_Basic
public import Definitions.hex_f7.hex_0f.Def_NewtonianLipschitz_Field
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution :
    NewtonianPointSource.unitAxis.gravitationalParameter = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
