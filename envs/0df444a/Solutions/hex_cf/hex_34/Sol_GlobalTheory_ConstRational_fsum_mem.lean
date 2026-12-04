-- Prove2me | solution 1 for GlobalTheory.ConstRational.fsum_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:40:41.291152+00:00
-- url     : https://prove2.me/submissions/f178271d-bd9a-4d7c-b8b0-760c1022a967

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_ee.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcGenericFibrePointsBaseChangeStatement
import Definitions.hex_a6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PointFamiliesEqOfValuesLevelsUniversalFamilyStatement
import Definitions.hex_7a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFormalConvergence
import Definitions.hex_1d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaSumShiftStatement
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_b8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PointsFramesEq
import Theorems.hex_08.hex_7a.Thm_GlobalTheory_ArcPts_exists_formal_convergence


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ConstRational
variable {O : Type} [CommRing O] [StarRing O] (A : AnArc O)
namespace GlobalTheory.ConstRational
theorem _root_.solution (j : ℕ) [NeZero j] (α : A.X) (th : (Fin A.gB → ℂ) → ℂ) (hth : th ∈ A.Theta j α) (v : A.V) :
    A.FSum j α th v ∈ Conv.convLaurent := by
  obtain ⟨T, hT⟩ := exists_formal_convergence O A
  obtain ⟨h, -⟩ := ((hT T le_rfl j).1 α th hth).1 v
  exact Conv.halfRing_le_convLaurent T h
end GlobalTheory.ConstRational
