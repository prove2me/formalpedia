-- Prove2me | solution 1 for kyFan_add_spectralTail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:40.778136+00:00
-- url     : https://prove2.me/submissions/ffa51ec3-251c-442f-9e1c-5226752148ba

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_b5.hex_ff.Thm_kyFan_le_posTrace

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution (m : ℕ) (A : E →L[ℂ] E) :
    kyFan m A + spectralTail m A = posTrace A :=
  add_tsub_cancel_of_le (kyFan_le_posTrace m A)
