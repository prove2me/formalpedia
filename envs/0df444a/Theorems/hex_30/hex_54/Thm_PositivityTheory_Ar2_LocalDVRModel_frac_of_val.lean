-- Prove2me | Theorems.hex_30.hex_54.Thm_PositivityTheory_Ar2_LocalDVRModel_frac_of_val
-- name    : PositivityTheory.Ar2.LocalDVRModel.frac_of_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:32:36.531547+00:00
-- url     : https://prove2.me/theorems/3054573e-afbd-5460-a6d3-809d1a9fd13f
-- title:
--   Local DVRModel: frac of val
-- statement:
--   The Local DVRModel construction uses the frac of val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalModelCharts/ExistsLocalModelDvr.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalModelCharts/ExistsLocalModelDvr.lean#L19-L25

import Mathlib
import Mathlib
import Definitions.hex_b8.hex_e2.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasBareNormDisc
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_63.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicEmbeddingValuationSubringStatement
import Definitions.hex_d3.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicEmbeddingDiscreteValuationRingStatement
import Definitions.hex_89.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PartIHolds
import Definitions.hex_1a.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModuliSchemesExist
import Definitions.hex_76.hex_66.Def_Development_WeilBound_CoreStatements_LocalModelCharts_ExistsLocalModelDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Br
open PositivityTheory PositivityTheory.Ar2 PositivityTheory.Ar2.LocalDVRModel

theorem PositivityTheory.Ar2.LocalDVRModel.frac_of_val {K : Type} [Field K] (V : ValuationSubring K) (x : K) :
    ∃ a b : V, V.subtype b ≠ 0 ∧ x * V.subtype b = V.subtype a := by sorry
