-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms.ActionLaws.exists_mulAction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:02.808428+00:00
-- url     : https://prove2.me/submissions/ee74e2d0-7289-44c6-a291-b90eef473d8c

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
theorem _root_.solution (h : ActionLaws R) (S : Type) [CommRing S] [Algebra c.F S] :
    ∃ _ : MulAction Gᵐᵒᵖ (FrPt Xo c S), ∀ (g : G) (y y' : FrPt Xo c S), R g S y y' ↔ y' = MulOpposite.op g • y := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h
  choose a ha using fun g => h1 g S
  refine ⟨{ smul := fun g y => a g.unop y
            one_smul := fun y => h2 1 S y _ _ (ha 1 y) (h3 S y)
            mul_smul := fun g k y => h2 _ S y _ _ (ha _ y) (h4 _ _ S _ _ _ (ha k.unop y) (ha g.unop _)) },
    fun g y y' => ⟨fun r => h2 g S y _ _ r (ha g y), fun e => e ▸ ha g y⟩⟩
end ActionLaws
end GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms
