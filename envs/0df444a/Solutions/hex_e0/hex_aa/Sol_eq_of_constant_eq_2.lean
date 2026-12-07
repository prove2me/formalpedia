-- Prove2me | solution 2 for eq_of_constant_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:44:47.377113+00:00
-- url     : https://prove2.me/submissions/f5ff15ab-ce63-4967-91ce-b7ea90138112

import Mathlib.Data.Fintype.Sum
import Init.Data.ToString.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Vector
import Mathlib.Tactic.Linarith
import Definitions.hex_eb.hex_5b.Def_Bdd_Nary
import Definitions.hex_54.hex_a8.Def_Bdd_DecisionTree
import Definitions.hex_1c.hex_88.Def_Bdd_Basic
set_option autoImplicit true
open Pointer
open Bdd
attribute [local instance_reducible] OBdd Bdd.Ordered
theorem solution {α β} {c c' : β} [Inhabited α] :
    Function.const α c = Function.const α c' → c = c' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
