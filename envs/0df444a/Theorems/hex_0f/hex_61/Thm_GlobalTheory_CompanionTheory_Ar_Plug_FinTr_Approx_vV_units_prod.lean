-- Prove2me | Theorems.hex_0f.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Plug_FinTr_Approx_vV_units_prod
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.FinTr.Approx.vV_units_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:36:45.811178+00:00
-- url     : https://prove2.me/theorems/0f611608-b7f7-5464-856b-5aad01d94509
-- title:
--   Approx: v V units prod
-- statement:
--   The Approx construction uses the v V units prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WeightSectionComponentValue.lean#L81-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WeightSectionComponentValue.lean#L81-L96

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_7b.hex_7e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntMemModelSmall
import Definitions.hex_4f.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdZpowLe
import Definitions.hex_ee.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AllWeightSectionsCompat
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_b4.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_NotFamConstZero
import Definitions.hex_62.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicApproximationCompleteDvrStatement
import Definitions.hex_69.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralFrameSubalgebraRelayStatement
import Definitions.hex_fe.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChartNonzeroDenominatorStatement
import Definitions.hex_19.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeightSectionComponentValue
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.FinTr GlobalTheory.CompanionTheory.Ar.Plug.FinTr.Approx

theorem GlobalTheory.CompanionTheory.Ar.Plug.FinTr.Approx.vV_units_prod {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K]
    [IsFractionRing V K] {I : Type} (s : Finset I) (t : I → Kˣ) (e : I → ℤ) :
    vV V (((∏ i ∈ s, t i ^ e i : Kˣ)) : K) = ∑ i ∈ s, e i * vV V ((t i : Kˣ) : K) := by sorry
