-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.face_projection_cup1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:02:48.410658+00:00
-- url     : https://prove2.me/submissions/69a6d806-f892-4f66-b8c2-c7a0322892b1

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
variable {F}
namespace GlobalTheory.CompanionTheory.HopfC
theorem _root_.solution {n m : ℕ} (e : Fin (n + 2) →o Fin (m + 1)) (x : Cn F 1) (z : Cn F n) :
    pr F e (cup1 F n x z) = pr F (e.comp (fr n)) x * pr F (e.comp (dl 0)) z := by
  rw [cup1_apply, map_mul, pr_pr, pr_pr]
end GlobalTheory.CompanionTheory.HopfC
