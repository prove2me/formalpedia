-- Prove2me | Theorems.hex_04.hex_7a.Thm_GlobalTheory_CompanionTheory_GroupLaw_isPullForm_zero
-- name    : GlobalTheory.CompanionTheory.GroupLaw.isPullForm_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T05:15:21.972291+00:00
-- url     : https://prove2.me/theorems/047a6802-f1f7-5805-8c77-6d6dc13ed796
-- title:
--   Group Law: is Pull Form zero
-- statement:
--   The Group Law construction uses the is Pull Form zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BilinearStatementWithDescentHypotheses.lean#L497-L511
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BilinearStatementWithDescentHypotheses.lean#L497-L511

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTripleRestrictCompositeInjectiveSecond
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_79.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BilinearStatementWithDescentHypotheses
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj KaehlerDifferential
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GroupLaw
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.GroupLaw.isPullForm_zero {Y Z : Over (Sp R)} (f : Y ⟶ Z) (sY : Stein (OAff Y.hom))
    (β : ClosedForm Z.hom) (e : PH f (clForm _ β) = 0) : IsPullForm (wOver f) β.1 0 := by sorry
