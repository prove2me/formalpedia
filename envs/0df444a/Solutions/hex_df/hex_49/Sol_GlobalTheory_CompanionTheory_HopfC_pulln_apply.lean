-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.pulln_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:41:52.57944+00:00
-- url     : https://prove2.me/submissions/16f9cf68-f4fa-4750-bb8a-030f81def52f

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries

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
variable (F)
variable {F}
variable (F)
variable {F} {D : Type} [Category.{0} D] {G : D ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.HopfC
theorem _root_.solution (m : CoefMap (RingHom.id R) F G) (n : ℕ) (f : Cn F n) (c : Fin (n + 1) ⥤ D) :
    pulln m n f c = m.α (c.obj (Fin.last n)) (f (c ⋙ m.G)) := rfl
end GlobalTheory.CompanionTheory.HopfC
