-- Prove2me | solution 2 for RawBdd.cook_low
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:32:46.584643+00:00
-- url     : https://prove2.me/submissions/7ce421b4-3db5-4c88-b25b-d39956306990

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
open RawBdd
theorem solution {rn : RawNode n} {h1} {h2} : rn.lo.cook (m := m) h1 = (rn.cook h2).low := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
