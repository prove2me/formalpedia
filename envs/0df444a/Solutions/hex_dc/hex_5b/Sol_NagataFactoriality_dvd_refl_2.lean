-- Prove2me | solution 2 for NagataFactoriality.dvd_refl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:28:00.29371+00:00
-- url     : https://prove2.me/submissions/cdbeff9a-b99c-46fe-8f63-65338feb4f49

import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Definitions.hex_b1.hex_e9.Def_NagataFactoriality_Basic_Ring
import Definitions.hex_56.hex_a4.Def_NagataFactoriality_Basic_Divisibility
set_option autoImplicit false
open NagataFactoriality
open scoped BigOperators
theorem solution {α : Type*} [CommMonoid α] (a : α) : a ∣ a := by 
  first | rfl | exact le_rfl | simp
