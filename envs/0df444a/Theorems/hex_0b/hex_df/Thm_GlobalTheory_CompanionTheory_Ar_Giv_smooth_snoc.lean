-- Prove2me | Theorems.hex_0b.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Giv_smooth_snoc
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.smooth_snoc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:27:03.902077+00:00
-- url     : https://prove2.me/theorems/0bdfd11a-5442-54df-8914-a1903205733d
-- title:
--   Giv: smooth snoc
-- statement:
--   The Giv construction uses the smooth snoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PointsIntegralIndependentOfMetric.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PointsIntegralIndependentOfMetric.lean#L49-L56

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
import Definitions.hex_b2.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_MetricLocal
import Definitions.hex_bb.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionNumberMetricChange
import Definitions.hex_ca.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsSmoothWeightConstNearEmbeddings
import Definitions.hex_fc.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionLocConstTrivial
import Definitions.hex_be.hex_12.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegralZeroOfLocallyConstantStatement
import Definitions.hex_bb.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegralIndependentOfMetric
import Theorems.hex_dd.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Tele_smooth_snoc
import Theorems.hex_44.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_smooth_snoc_c94dbaca1efc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Giv.smooth_snoc {D : ℕ} {W : Fin D → HermLine ι} (hW : ∀ j, IsSmoothHerm (W j)) {X : HermLine ι}
    (hX : IsSmoothHerm X) (j : Fin (D + 1)) :
    IsSmoothHerm ((Fin.snoc W X : Fin (D + 1) → HermLine ι) j) := by sorry
