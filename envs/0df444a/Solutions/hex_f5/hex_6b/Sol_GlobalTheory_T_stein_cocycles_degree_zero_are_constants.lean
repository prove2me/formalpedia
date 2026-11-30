-- Prove2me | solution 1 for GlobalTheory.T.stein_cocycles_degree_zero_are_constants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:04:50.78519+00:00
-- url     : https://prove2.me/submissions/1156f132-3eb8-4ef0-82c9-9faeabc9831f

import Mathlib
import Definitions.hex_9a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SteinCocyclesDegreeZeroAreConstants
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_25.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SteinCocyclesDegreeZeroAreConstantsStatement
import Theorems.hex_e3.hex_57.Thm_GlobalTheory_CompanionTheory_HopfC_stein_cn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : DictSt → ∀ {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R), Stein F → (∀ f : Cn F 0, dn F 0 f = 0 → ∃ r : R, f = r • (1 : Cn F 0)) ∧ ∀ r : R, r • (1 : Cn F 0) = 0 → r = 0 := by
  first | exact @GlobalTheory.CompanionTheory.HopfC.stein_cn | exact GlobalTheory.CompanionTheory.HopfC.stein_cn | (intros; apply GlobalTheory.CompanionTheory.HopfC.stein_cn <;> assumption)
end _root_.GlobalTheory.T
