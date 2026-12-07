-- Prove2me | solution 3 for Path.path_length_ge_trace_length
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:42.635312+00:00
-- url     : https://prove2.me/submissions/f90441cf-19b6-4dc0-80ed-cecce82dc375

import Definitions.hex_1a.hex_c7.Def_EventStructures_Family_Basic
import Definitions.hex_3c.hex_5f.Def_EventStructures_Family_Trace
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Nat.Find
import Definitions.hex_a9.hex_a8.Def_EventStructures_Family_Path
set_option autoImplicit true
variable {L : Type*} (F : ConfFamily L)
open ConfFamily
local infix:50 " ⊢ " => enables F
open Path
local infixr:60 " ≈ₚ " => PathEquiv F
theorem solution {c₁ c₂ : Conf F} (p : Path F c₁ c₂) :
    length F p = (trace F p).length := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
