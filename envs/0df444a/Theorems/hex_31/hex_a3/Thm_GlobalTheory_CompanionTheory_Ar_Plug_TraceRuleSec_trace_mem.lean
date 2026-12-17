-- Prove2me | Theorems.hex_31.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Plug_TraceRuleSec_trace_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.TraceRuleSec.trace_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:48:18.899457+00:00
-- url     : https://prove2.me/theorems/31a315fa-691f-50df-9111-4176642f9d87
-- title:
--   Trace Rule Sec: trace mem
-- statement:
--   The Trace Rule Sec construction uses the trace mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CompLawsTowerBound.lean#L80-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CompLawsTowerBound.lean#L80-L105

import Mathlib
import Definitions.hex_71.hex_bf.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GeoRead
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_ad.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegerExponentSectionOfChartRegular
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_f0.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionsGenericIndicators
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_ee.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameRelayStatement
import Definitions.hex_bc.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameOfGeoRead
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_f9.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompLawsTowerBound
import Theorems.hex_07.hex_51.Thm_GlobalTheory_AdLat_UnitRoot_trace_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.TraceRuleSec

theorem GlobalTheory.CompanionTheory.Ar.Plug.TraceRuleSec.trace_mem {K L : Type} [Field K] [Field L] (R : Subring K) (φ : K →+* L)
    (hR : ∀ a : K, IsIntegral R a → a ∈ R) (x : L)
    (hx : ∀ V : ValuationSubring L, (∀ a : R, φ a ∈ V) → x ∈ V) :
    letI := φ.toAlgebra; Algebra.trace K L x ∈ R := by sorry
