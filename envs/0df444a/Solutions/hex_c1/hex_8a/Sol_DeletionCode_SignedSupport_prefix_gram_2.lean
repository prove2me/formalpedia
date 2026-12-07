-- Prove2me | solution 2 for DeletionCode.SignedSupport.prefix_gram
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:36:02.544571+00:00
-- url     : https://prove2.me/submissions/29a24182-9b30-4468-bda4-7ea197a7fd6e

import Definitions.hex_00.hex_21.Def_DeletionCode_SupportComponents
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Definitions.hex_cb.hex_a9.Def_DeletionCode_SignedSupport
set_option autoImplicit true
open DeletionCode DeletionCode.SignedSupport
open Windows RootSelection
open scoped BigOperators
theorem solution {B : Type*} (F : Family B) (L : ℕ)
    (b : B) (side : Bool) (i : ℕ) :
    gramPrefix (gram (F.path b side) L i) = SupportComponents.vertex F L b side i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
