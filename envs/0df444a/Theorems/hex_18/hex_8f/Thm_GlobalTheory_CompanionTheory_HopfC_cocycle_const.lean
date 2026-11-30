-- Prove2me | Theorems.hex_18.hex_8f.Thm_GlobalTheory_CompanionTheory_HopfC_cocycle_const
-- name    : GlobalTheory.CompanionTheory.HopfC.cocycle_const
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:00:44.250029+00:00
-- url     : https://prove2.me/theorems/188f9365-3f54-52ab-8ba9-0fdc5818bba9
-- title:
--   Hopf C: cocycle const
-- statement:
--   The Hopf C construction uses the cocycle const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoxEvaluationPullbackLeftRight.lean#L24-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoxEvaluationPullbackLeftRight.lean#L24-L35

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_70.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoxEvaluationPullbackLeftRight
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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C]

theorem GlobalTheory.CompanionTheory.HopfC.cocycle_const (F : C ⥤ CommAlgCat.{0} R) (T₀ : C) (x : Cn F 1) (hx : dn F 1 x = 0) :
    x ((Functor.const (Fin (1 + 1))).obj T₀) = 0 := by sorry
