-- Prove2me | solution 1 for kyFan_mono
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T17:57:54.461046+00:00
-- url     : https://prove2.me/submissions/bc92e146-2d3a-4d40-9247-4be76214b1b2

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem solution {m m' : ℕ} (h : m ≤ m') (A : E →L[ℂ] E) : kyFan m A ≤ kyFan m' A := by
  unfold kyFan
  exact iSup_mono fun n => iSup_mono' fun hn => ⟨hn.trans h, le_rfl⟩
