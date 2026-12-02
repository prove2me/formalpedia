-- Prove2me | Theorems.hex_45.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_LatEmbEx_trace_zero_of_int
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatEmbEx.trace_zero_of_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T17:33:32.027575+00:00
-- url     : https://prove2.me/theorems/458f661e-ce0e-5907-b1c6-9cda050187c2
-- title:
--   Lat Emb Ex: trace zero of int
-- statement:
--   The Lat Emb Ex construction uses the trace zero of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsLatticeEmbedding.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsLatticeEmbedding.lean#L27-L41

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_de.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CMFieldDegreeEqTwiceCardStatement
import Definitions.hex_65.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenusEqCardMulSignatureStatement
import Definitions.hex_ca.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LatticeRationalEmbeddingStatement
import Definitions.hex_62.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AlternatingFormHermitianDescentStatement
import Definitions.hex_e1.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SkewHermitianFormExistsStatement
import Definitions.hex_db.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AlternatingFormLatticeCompatibleStatement
import Definitions.hex_bd.hex_75.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealBasisFromLatticeBasisStatement
import Definitions.hex_69.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EmbeddingInverseRootImaginaryStatement
import Definitions.hex_e8.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsLatticeEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatEmbEx

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatEmbEx.trace_zero_of_int {E : Type} [Field E] [NumberField E] (w : E)
    (hw : ∀ a : 𝓞 E, Algebra.trace ℚ E ((a : E) * w) = 0) : w = 0 := by sorry
