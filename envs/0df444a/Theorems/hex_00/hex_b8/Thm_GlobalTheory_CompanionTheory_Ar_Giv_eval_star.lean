-- Prove2me | Theorems.hex_00.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Giv_eval_star
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.eval_star
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:54:39.456132+00:00
-- url     : https://prove2.me/theorems/00b8efe0-702b-5a94-9944-c3278e8ab0de
-- title:
--   Giv: eval star
-- statement:
--   The Giv construction uses the eval star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PointsIntegralConjugationSymmetry.lean#L82-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PointsIntegralConjugationSymmetry.lean#L82-L87

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_1c.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceDegree
import Definitions.hex_a9.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingPieces
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_89.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegralConjugationSymmetry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology NumberField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open MeasureTheory
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Giv.eval_star (z : (Σ k, ι k) → ℂ) (f : MRing ι) :
    eval (star z) (map (Int.castRingHom ℂ) f) =
      starRingEnd ℂ (eval z (map (Int.castRingHom ℂ) f)) := by sorry
