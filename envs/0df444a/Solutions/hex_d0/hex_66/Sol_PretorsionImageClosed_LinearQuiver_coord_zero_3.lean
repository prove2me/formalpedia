-- Prove2me | solution 3 for PretorsionImageClosed.LinearQuiver.coord_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:39.887144+00:00
-- url     : https://prove2.me/submissions/8870cf48-af59-41f0-a674-f47639e390ff

module
public import Definitions.hex_2b.hex_9e.Def_PretorsionImageClosed_LinearQuiver_Decomposition
public import Definitions.hex_86.hex_ac.Def_PretorsionImageClosed_LinearQuiver_Indecomposables
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits
open PretorsionImageClosed.LinearQuiver
universe u
variable {k : Type u} [Field k] {n : ℕ}
theorem solution (c d a b i : Fin n) : coord (0 : interval k c d ⟶ interval k a b) i = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold interval; first | rfl | simp_all | ring | omega | grind | aesop)
