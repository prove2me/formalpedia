-- Prove2me | Theorems.hex_0c.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_Fan_RadicalConeComparison_exists_nat_bound
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.RadicalConeComparison.exists_nat_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:36:59.318485+00:00
-- url     : https://prove2.me/theorems/0cecbaf3-9f49-5ea9-9b8c-a3dc77e37c96
-- title:
--   Radical Cone Comparison: exists nat bound
-- statement:
--   The Radical Cone Comparison construction uses the exists nat bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/BalancedFormDecompositionBound.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/BalancedFormDecompositionBound.lean#L57-L59

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_c0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealConeCoveredByStarAtPoint
import Definitions.hex_f9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRStarDepthLeOfCentreBound
import Definitions.hex_ef.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionSubordinateToFan
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedGeneratorsStarSubdivisionCone
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_e2.hex_b7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_BalancedNonnegFormInPsdCone
import Definitions.hex_51.hex_51.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarFunctionLinearOnCell
import Definitions.hex_26.hex_b1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_BalancedFormDecompositionBound
import Theorems.hex_3c.hex_a7.Thm_GlobalTheory_PolFan_StarGens_exists_nat_bound
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.RadicalConeComparison
variable {O : Type} [CommRing O] {bar : O → O} {X Y : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
  [AddCommGroup Y] [Module O Y] [Module.Finite O Y]

theorem GlobalTheory.CompanionTheory.Ar.Fan.RadicalConeComparison.exists_nat_bound {α : Type} {S : Set α} (hS : S.Finite) (f : α → ℝ) : ∃ b : ℕ, ∀ x ∈ S, f x ≤ b := by sorry
