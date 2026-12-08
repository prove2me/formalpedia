-- Prove2me | solution 3 for NewtonianLipschitz.NewtonianPointSource.unitAxis_gravitationalParameter_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:39:22.098455+00:00
-- url     : https://prove2.me/submissions/a9247a5e-e6cc-40d8-934d-80b555ec70cf

module
public import Definitions.hex_8a.hex_be.Def_NewtonianLipschitz_Basic
public import Definitions.hex_f7.hex_0f.Def_NewtonianLipschitz_Field
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution :
    NewtonianPointSource.unitAxis.gravitationalParameter = 1 := by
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
  | (try unfold NewtonianPointSource.unitAxis.gravitationalParameter; first | rfl | simp_all | ring | omega | grind | aesop)
