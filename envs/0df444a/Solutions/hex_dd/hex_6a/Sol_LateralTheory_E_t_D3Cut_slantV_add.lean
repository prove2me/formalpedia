-- Prove2me | solution 1 for LateralTheory.E.t_D3Cut.slantV_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:49:30.692881+00:00
-- url     : https://prove2.me/submissions/e28ebebd-9e46-42d7-b35d-a5dbd4180baa

import Definitions.hex_6a.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterDThree
import Definitions.hex_03.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_EtaleGroupHomologySlantOfDeltaCochain
import Theorems.hex_8e.hex_d1.Thm_LateralTheory_E_t_D3Cut_slantHom_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_D3Cut
variable (R : Type) [CommRing R] {Γ : Type} [Group Γ] (X : Scheme.{0}) {m : ℕ}
namespace LateralTheory.E.t_D3Cut
theorem _root_.solution (c c' : (Fin m → Γ) →₀ R) : slantV R X (c + c') = slantV R X c + slantV R X c' := by
  unfold slantV
  rw [slantHom_add]
  erw [Preadditive.add_comp, Preadditive.comp_add]
end LateralTheory.E.t_D3Cut
