-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms.ActionLaws.comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:17:52.106465+00:00
-- url     : https://prove2.me/submissions/1a8a65d4-0cdc-44ef-8875-ee587a6594a7

import Mathlib
import Definitions.hex_71.hex_89.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsCombAt
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_87.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LevelCarrying

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable {G : Type} [Group G] (R : RelFam Xo c G)
variable {R}
namespace GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms
namespace ActionLaws
theorem _root_.solution (h : ActionLaws R) {G' : Type} [Group G'] (f : G' →* G) :
    ActionLaws (fun g => R (f g) : RelFam Xo c G') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun g => h1 (f g), fun g => h2 (f g), fun S _ _ y => ?_, fun g k S _ _ y y' y'' a b => ?_,
    fun g => h5 (f g), fun g => h6 (f g)⟩
  · show R (f 1) S y y
    rw [map_one]; exact h3 S y
  · show R (f (g * k)) S y y''
    rw [map_mul]; exact h4 _ _ S y y' y'' a b
end ActionLaws
end GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms
