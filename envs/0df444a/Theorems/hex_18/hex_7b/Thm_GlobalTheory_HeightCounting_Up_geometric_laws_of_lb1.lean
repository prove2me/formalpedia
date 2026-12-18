-- Prove2me | Theorems.hex_18.hex_7b.Thm_GlobalTheory_HeightCounting_Up_geometric_laws_of_lb1
-- name    : GlobalTheory.HeightCounting.Up.geometric_laws_of_lb1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T09:41:31.567147+00:00
-- url     : https://prove2.me/theorems/187b0205-3048-599a-87d0-5d8bcfe3e6f3
-- title:
--   Up: geometric laws of lb1
-- statement:
--   The Up construction uses the geometric laws of lb1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeometricLawsAllStates.lean#L20-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeometricLawsAllStates.lean#L20-L40

import Mathlib
import Definitions.hex_cd.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriedThTw
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceModelImp
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DofOTw
import Definitions.hex_7e.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyPtsOfReading
import Definitions.hex_0e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Detects
import Definitions.hex_3c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSumLeOfLe
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeUnitOfExportTie
import Definitions.hex_da.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeQuotientIntegralFramedPointCompleteFieldStatement
import Definitions.hex_72.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyTransferEquiv
import Definitions.hex_dc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitHeckePrimeOffLevelOfHeckeIndexPlaceStatement
import Definitions.hex_a7.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeGeometricAllStatesStatement
import Definitions.hex_eb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeometricLawsAllStates
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.HeightCounting.Up.geometric_laws_of_lb1 : PrN → SerN → ∀ hL : GlobalTheory.Published.LocalLanglandsGL, AllSt fun _ _ _ _ _ P x => ∀ (l : SeriesLevel hL x) (i : (Dof x).ntw.Tw), GlobalTheory.GeoTie.GeoLaws l.b.YS x.m.z.geo.fw ((Dof x).nth.iC i) := by sorry
