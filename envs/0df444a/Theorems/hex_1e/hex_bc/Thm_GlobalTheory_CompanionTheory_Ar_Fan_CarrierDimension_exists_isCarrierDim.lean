-- Prove2me | Theorems.hex_1e.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_Fan_CarrierDimension_exists_isCarrierDim
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.CarrierDimension.exists_isCarrierDim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:20:50.510555+00:00
-- url     : https://prove2.me/theorems/1ebc9d3a-9fa8-5a14-b898-eb44b15dcb7e
-- title:
--   Carrier Dimension: exists is Carrier Dim
-- statement:
--   The Carrier Dimension construction uses the exists is Carrier Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsCarrierDimensionLabel.lean#L30-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsCarrierDimensionLabel.lean#L30-L53

import Mathlib
import Definitions.hex_57.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantCarrierDimPolyFan
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_68.hex_d5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CellFaceOfFaceCutStatement
import Definitions.hex_e2.hex_59.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CellOfQuotientRadicalConeStatement
import Definitions.hex_8b.hex_2f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CellOfQuotientCellStatement
import Definitions.hex_bd.hex_b2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CarrierFunctionTwistedGaloisStatement
import Definitions.hex_38.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsCarrierDimensionLabel
import Theorems.hex_af.hex_6c.Thm_GlobalTheory_PolFan_CarDim_exists_isCarrierDim
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.CarDim GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.CarrierDimension

theorem GlobalTheory.CompanionTheory.Ar.Fan.CarrierDimension.exists_isCarrierDim : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (w0 : O), CMOrd O bar → ∀ (q : ℕ) (ψ : InvFun O), (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Dominates bar X) → IsPolyFan bar q ψ → IsTwG w0 ψ → ∃ lab : InvFun O, IsTwG w0 lab ∧ IsCarrierDim bar q ψ lab := by sorry
