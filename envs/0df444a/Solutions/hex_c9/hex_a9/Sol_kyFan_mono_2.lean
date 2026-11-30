-- Prove2me | solution 2 for kyFan_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:30.869267+00:00
-- url     : https://prove2.me/submissions/ebf9df52-d377-45ed-b919-bc2395d5521f

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution {m m' : ℕ} (h : m ≤ m') (A : E →L[ℂ] E) : kyFan m A ≤ kyFan m' A :=
  iSup_mono fun _ => iSup_mono' fun hn => ⟨hn.trans h, le_rfl⟩
