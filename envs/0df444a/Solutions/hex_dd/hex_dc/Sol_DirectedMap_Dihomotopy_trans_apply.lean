-- Prove2me | solution 1 for DirectedMap.Dihomotopy.trans_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:25:57.873179+00:00
-- url     : https://prove2.me/submissions/8587ab37-ea23-4d07-b7f2-6013c8ce9e4b

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_1c.hex_bc.Def_Lean4_stretch_path
import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy

set_option autoImplicit true
noncomputable section
open DirectedMap
open DirectedMap DirectedUnitInterval
open unitIAux
open scoped unitInterval
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [DirectedSpace X] [DirectedSpace Y] [DirectedSpace Z]
open DirectedMap.Dihomotopy
variable {f₀ f₁ : D(X, Y)}
namespace DirectedMap.Dihomotopy
theorem _root_.solution {f₀ f₁ f₂ : D(X, Y)} (F : Dihomotopy f₀ f₁) (G : Dihomotopy f₁ f₂) (x : I × X) :
  (F.trans G) x =
  if h : (x.1 : ℝ) ≤ 1/2 then
    F (⟨2 * x.1, (unitInterval.mul_pos_mem_iff two_pos).2 ⟨x.1.2.1, h⟩⟩, x.2)
  else
    G (⟨2 * x.1 - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, x.1.2.2⟩⟩, x.2) := by
  have : ((dihom_to_hom F).trans (dihom_to_hom G)) x = (F.trans G) x := rfl
  rw [←this]
  exact ContinuousMap.Homotopy.trans_apply _ _ x
end DirectedMap.Dihomotopy
