-- Prove2me | solution 2 for star_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:46:14.667522+00:00
-- url     : https://prove2.me/submissions/b6d9f279-440a-49ad-a2c7-7db6dc9c321e

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_fb.hex_2f.Thm_adjoint_shift

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ENNReal
theorem _root_.solution : star shift = shiftAdj := adjoint_shift
