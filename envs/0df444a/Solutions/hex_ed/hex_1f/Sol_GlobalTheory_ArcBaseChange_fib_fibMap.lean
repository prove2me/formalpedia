-- Prove2me | solution 1 for GlobalTheory.ArcBaseChange.fib_fibMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:45:35.942032+00:00
-- url     : https://prove2.me/submissions/77dd33c6-b9f6-4282-9f65-8bc28cb6f1cf

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcGenericFibrePointsBaseChange
import Theorems.hex_9a.hex_10.Thm_GlobalTheory_ArcBaseChange_fib_fst
import Theorems.hex_df.hex_2b.Thm_GlobalTheory_ArcBaseChange_fib_snd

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
theorem _root_.solution (x : Over.mk y ⟶ G) : fib (toSmall y f ≫ x) ≫ fibMap G y f = spMap f ≫ fib x := by
  apply pullback.hom_ext
  · rw [Category.assoc, ← fibMap_fst, fib_fst, Category.assoc, fib_fst]; rfl
  · rw [Category.assoc, fibMap_snd, ← Category.assoc, fib_snd, Category.assoc, fib_snd, Category.id_comp,
      Category.comp_id]
end GlobalTheory.ArcBaseChange
