-- Prove2me | solution 1 for kyFan_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:19:04.828942+00:00
-- url     : https://prove2.me/submissions/721b52a9-ccd7-46db-82c4-3ceccc5bb990

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_de.hex_e7.Thm_kyFan_le_mul_norm

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution (m : ℕ) (A : E →L[ℂ] E) : kyFan m A ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (kyFan_le_mul_norm m A)
