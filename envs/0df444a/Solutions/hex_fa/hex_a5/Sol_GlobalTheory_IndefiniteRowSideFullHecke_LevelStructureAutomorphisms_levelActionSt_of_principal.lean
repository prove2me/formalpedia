-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms.levelActionSt_of_principal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:07.623662+00:00
-- url     : https://prove2.me/submissions/982e79b1-364c-4f8d-a775-4af2712913d4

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
variable {D : D7}
namespace GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms
theorem _root_.solution (h : PrincipalLevelAction) (D : D7) : LevelActionSt D :=
  fun _ hp _ _ => ⟨h _ _ _ _ _ _ hp.2.1.2, fun _ _ => h _ _ _ _ _ _ hp.2.1.2⟩
end GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms
