-- Prove2me | Theorems.hex_28.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Fan_BarycentricSubdivision_baryStep
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.BarycentricSubdivision.baryStep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:07:10.019246+00:00
-- url     : https://prove2.me/theorems/286db813-38e6-5673-8e5e-4554611d0e8f
-- title:
--   Barycentric Subdivision: bary Step
-- statement:
--   The Barycentric Subdivision construction uses the bary Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/BarycentricStageExtension.lean#L18-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/BarycentricStageExtension.lean#L18-L98

import Mathlib
import Definitions.hex_48.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BarycentricSubdivisionStarStepCells
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_2c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierDimLeOfAddCellGeneratorsStatement
import Definitions.hex_a8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionBarycentreCellNextStageStatement
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_aa.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsStarSubdivisionStatement
import Definitions.hex_9c.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsMarkingCentreFunctionStatement
import Definitions.hex_03.hex_ad.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CellFaceRestrictionStatement
import Definitions.hex_9c.hex_39.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_BarycentricStageExtension
import Theorems.hex_dc.hex_ed.Thm_GlobalTheory_PolFan_baryStep
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.BarycentricSubdivision

theorem GlobalTheory.CompanionTheory.Ar.Fan.BarycentricSubdivision.baryStep : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (w0 : O), CMOrd O bar → ∀ (q : ℕ) (ψ lab φ : InvFun O) (i : ℕ), (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Dominates bar X) → IsPolyFan bar q ψ → IsTwG w0 ψ → IsTwG w0 lab → IsCarrierDim bar q ψ lab → IsTwG w0 φ → IsBaryStage bar q ψ lab φ (i + 1) → ∃ φ' : InvFun O, IsTwG w0 φ' ∧ IsBaryStage bar q ψ lab φ' i := by sorry
