-- Prove2me | solution 2 for SCCThm8.Rig.prod_ind
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:53:17.520481+00:00
-- url     : https://prove2.me/submissions/e2eb760b-ed7a-4e66-ae7d-beb98cb3599f

module
public import Definitions.hex_b0.hex_e7.Def_SCCThm8_Defs
public import Definitions.hex_07.hex_f9.Def_SCCThm8_Rigidity
set_option autoImplicit true
@[expose] public section
public section
open SCCThm8
open Finset
open SCCThm8.Rig
variable {n : ℕ}
theorem solution {H : Type*} [CommGroup H] (g' : Fin n → H) (S : Finset (Fin n)) :
    ∏ i, g' i ^ (if i ∈ S then (1 : ℤ) else 0) = ∏ i ∈ S, g' i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
