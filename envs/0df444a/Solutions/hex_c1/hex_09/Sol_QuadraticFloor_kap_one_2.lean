-- Prove2me | solution 2 for QuadraticFloor.kap_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:45:51.957989+00:00
-- url     : https://prove2.me/submissions/43dd7cb0-6ec4-4cdc-818e-714cad282fc8

module
public import Definitions.hex_11.hex_b6.Def_QuadraticFloor_RootCount
public import Definitions.hex_da.hex_52.Def_QuadraticFloor_Eta
set_option autoImplicit true
@[expose] public section
public section
open QuadraticFloor
open Finset
theorem solution (p : ℕ) : kap p 1 = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
