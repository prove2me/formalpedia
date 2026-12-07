-- Prove2me | solution 2 for PretorsionImageClosed.LinearQuiver.coord_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:37:53.33723+00:00
-- url     : https://prove2.me/submissions/cbd615c0-daf4-477c-8f08-140ce3e535ca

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
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
