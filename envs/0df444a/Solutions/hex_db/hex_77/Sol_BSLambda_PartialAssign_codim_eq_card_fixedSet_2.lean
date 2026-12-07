-- Prove2me | solution 2 for BSLambda.PartialAssign.codim_eq_card_fixedSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:01.254598+00:00
-- url     : https://prove2.me/submissions/2a3dd8d6-09bd-4fc6-a9be-17a3c19047bb

module
public import Definitions.hex_82.hex_8b.Def_LeanPool_BlockSpectralSensitivity_Defs_Cube
public import Definitions.hex_fc.hex_b9.Def_LeanPool_BlockSpectralSensitivity_Defs_Subcube
set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open BSLambda.PartialAssign
variable {V : Type*}
variable [Fintype V]
theorem solution (P : PartialAssign V) : P.codim = P.fixedSet.card := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
