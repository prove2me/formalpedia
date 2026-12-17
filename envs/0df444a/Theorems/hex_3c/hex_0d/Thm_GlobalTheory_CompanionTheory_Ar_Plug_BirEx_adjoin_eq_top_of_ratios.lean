-- Prove2me | Theorems.hex_3c.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Plug_BirEx_adjoin_eq_top_of_ratios
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.BirEx.adjoin_eq_top_of_ratios
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:43:08.563047+00:00
-- url     : https://prove2.me/theorems/3c0d56e9-ef97-5d04-957e-6e0dc66c7a2f
-- title:
--   Bir Ex: adjoin eq top of ratios
-- statement:
--   The Bir Ex construction uses the adjoin eq top of ratios property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GoodOriginComponentSections.lean#L278-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GoodOriginComponentSections.lean#L278-L298

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_71.hex_bf.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GeoRead
import Definitions.hex_ad.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegerExponentSectionOfChartRegular
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_f0.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionsGenericIndicators
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_ee.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameRelayStatement
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_ee.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AllWeightSectionsCompat
import Definitions.hex_07.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerComponentsEquivOfGivenStatement
import Definitions.hex_03.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightIdentity
import Definitions.hex_75.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrame
import Definitions.hex_41.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompLawsRootModelRelayStatement
import Definitions.hex_6a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodOriginComponentSections
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.BirEx

theorem GlobalTheory.CompanionTheory.Ar.Plug.BirEx.adjoin_eq_top_of_ratios {F A B W : Type} [Field F] [Field A] [Field B] [Field W] [Algebra F A] (φ : A →+* B)
    (g : W →+* B) (hg : Function.Surjective g) {m : ℕ} (y : Fin (m + 1) → W)
    (hgen : Subfield.closure (Set.range fun ij : Fin (m + 1) × Fin (m + 1) => y ij.1 / y ij.2) = ⊤)
    (i₀ : Fin (m + 1)) (hy : y i₀ ≠ 0) (v : Fin (m + 1) → A) (hv : ∀ i, φ (v i) = g (y i / y i₀)) :
    IntermediateField.adjoin F (Set.range v) = ⊤ := by sorry
