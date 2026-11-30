-- Prove2me | Theorems.hex_25.hex_b5.Thm_PositivityTheory_HtPt_Htat_Lie_isBaseChange_lie
-- name    : PositivityTheory.HtPt.Htat.Lie.isBaseChange_lie
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:06:48.211874+00:00
-- url     : https://prove2.me/theorems/25b5ee7b-2329-509d-8b1a-1845988d986d
-- title:
--   Lie: is Base Change lie
-- statement:
--   The Lie construction uses the is Base Change lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatLie.lean#L106-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatLie.lean#L106-L161

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Definitions.hex_f6.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothGroupTangentLiftStatement
import Definitions.hex_da.hex_87.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieA
import Definitions.hex_57.hex_0c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieB
import Definitions.hex_ec.hex_52.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFin
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat
open PositivityTheory.HtPt.Htat.Lie
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]

theorem PositivityTheory.HtPt.Htat.Lie.isBaseChange_lie [Smooth G.hom] {R : Type} [CommRing R] (x : Sp R ⟶ S) {L : Type} [AddCommGroup L]
    [Module R L] (M : LieModel G x L) (R' : Type) [CommRing R'] [Algebra R R'] (L' : Type) [AddCommGroup L']
    [Module R' L'] [Module R L'] [IsScalarTower R R' L'] (M' : LieModel G (spMap (algebraMap R R') ≫ x) L')
    (β : L →ₗ[R] L') (hβ : ∀ e, (M'.pt (β e)).left = spMap (dualMap (algebraMap R R')) ≫ (M.pt e).left) :
    IsBaseChange R' β := by sorry
