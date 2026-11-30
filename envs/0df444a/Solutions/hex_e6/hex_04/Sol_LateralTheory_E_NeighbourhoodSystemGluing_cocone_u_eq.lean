-- Prove2me | solution 1 for LateralTheory.E.NeighbourhoodSystemGluing.cocone_u_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:56:14.721487+00:00
-- url     : https://prove2.me/submissions/62e71c37-45de-407c-8715-dfcf76eb658c

import Definitions.hex_31.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSysPf
import Definitions.hex_68.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_LeafNSysGlueOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.NeighbourhoodSystemGluing
open LateralTheory.E.LeafSHSysPf
namespace LateralTheory.E.NeighbourhoodSystemGluing
theorem _root_.solution {R : CommRingCat.{0}} {J : Type} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ CommRingCat.{0}) (u : ∀ j, R ⟶ D.obj j) (hu : ∀ {j j' : J} (g : j ⟶ j'), u j ≫ D.map g = u j')
    (c : Cocone D) (j j' : J) : u j ≫ c.ι.app j = u j' ≫ c.ι.app j' := by
  have h1 := c.w (IsFiltered.leftToMax j j')
  have h2 := c.w (IsFiltered.rightToMax j j')
  rw [← h1, ← h2, ← Category.assoc, ← Category.assoc, hu, hu]
end LateralTheory.E.NeighbourhoodSystemGluing
