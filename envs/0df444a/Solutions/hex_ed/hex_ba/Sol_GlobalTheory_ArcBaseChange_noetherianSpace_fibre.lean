-- Prove2me | solution 1 for GlobalTheory.ArcBaseChange.noetherianSpace_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:45:40.015275+00:00
-- url     : https://prove2.me/submissions/09fc383e-d689-4d18-a14a-2ac773ee2aff

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcGenericFibrePointsBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ArcBaseChange
open GlobalTheory.FieldBaseChange GlobalTheory.Points
variable {K F : Type} [Field K] [Field F] {S : Scheme.{0}} (G : Over S) (y : Sp K ⟶ S) (f : K →+* F)
variable {G y}
namespace GlobalTheory.ArcBaseChange
theorem _root_.solution [GrpObj G] (hG : IsSemiAbelian G) :
    TopologicalSpace.NoetherianSpace (pullback G.hom y : Scheme) := by
  have := hG.smooth
  have := hG.quasiCompact
  have : IsLocallyNoetherian (pullback G.hom y : Scheme) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd G.hom y)
  have : CompactSpace (pullback G.hom y : Scheme) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd G.hom y)
  have : IsNoetherian (pullback G.hom y : Scheme) := {}
  infer_instance
end GlobalTheory.ArcBaseChange
