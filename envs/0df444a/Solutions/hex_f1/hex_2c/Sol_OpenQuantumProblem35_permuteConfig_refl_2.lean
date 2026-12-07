-- Prove2me | solution 2 for OpenQuantumProblem35.permuteConfig_refl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:35:15.533454+00:00
-- url     : https://prove2.me/submissions/d87a96f4-5cf5-44d2-af8a-22bad3d5b83b

module
public import Mathlib
public import Definitions.hex_86.hex_2a.Def_AME125_Defs
set_option autoImplicit false
@[expose] public section
public section
open scoped BigOperators
open OpenQuantumProblem35
theorem solution {n d : ℕ} (x : Config n d) :
    permuteConfig (Equiv.refl (Fin n)) x = x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
