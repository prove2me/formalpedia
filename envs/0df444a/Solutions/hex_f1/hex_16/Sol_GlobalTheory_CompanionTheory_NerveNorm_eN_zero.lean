-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NerveNorm.eN_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:17:23.964752+00:00
-- url     : https://prove2.me/submissions/b2ef4658-7395-4cf3-8d7e-57db885807ac

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_8f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChainHomotopyFiniteProjector
import Theorems.hex_b0.hex_88.Thm_GlobalTheory_CompanionTheory_NerveNorm_d_unop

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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open AlgebraicTopology AlgebraicTopology.DoldKan Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NerveNorm
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
namespace GlobalTheory.CompanionTheory.NerveNorm
theorem _root_.solution : eN F 0 = LinearMap.id + hN F 0 ∘ₗ dn F 0 := by
  have h := (homotopyPInftyToId (simpX F)).comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add] at h
  have key : eN F 0 = hN F 0 ∘ₗ dn F 0 + LinearMap.id := by
    rw [← d_unop]
    exact congrArg (fun f => f.unop.hom) h
  exact key.trans (add_comm _ _)
end GlobalTheory.CompanionTheory.NerveNorm
