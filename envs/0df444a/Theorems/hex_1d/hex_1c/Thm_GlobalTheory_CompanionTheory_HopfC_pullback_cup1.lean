-- Prove2me | Theorems.hex_1d.hex_1c.Thm_GlobalTheory_CompanionTheory_HopfC_pullback_cup1
-- name    : GlobalTheory.CompanionTheory.HopfC.pullback_cup1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:02:24.626883+00:00
-- url     : https://prove2.me/theorems/1d1cee3d-e4d5-5ca0-bdf0-c251e285e57f
-- title:
--   Hopf C: pullback cup1
-- statement:
--   The Hopf C construction uses the pullback cup1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Cup1CoboundaryMemBoundaries.lean#L259-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Cup1CoboundaryMemBoundaries.lean#L259-L261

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

theorem GlobalTheory.CompanionTheory.HopfC.pullback_cup1 (m : CoefMap (RingHom.id R) F G) (n : ℕ) (x : Cn F 1) (z : Cn F n) :
    pulln m (n + 1) (cup1 F n x z) = cup1 G n (pulln m 1 x) (pulln m n z) := by sorry
