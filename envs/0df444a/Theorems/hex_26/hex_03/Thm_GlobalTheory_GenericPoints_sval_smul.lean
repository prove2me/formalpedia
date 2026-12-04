-- Prove2me | Theorems.hex_26.hex_03.Thm_GlobalTheory_GenericPoints_sval_smul
-- name    : GlobalTheory.GenericPoints.sval_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:44:52.22667+00:00
-- url     : https://prove2.me/theorems/260300f9-3d69-57b1-b692-f5024225b9e2
-- title:
--   Generic Points: sval smul
-- statement:
--   The Generic Points construction uses the sval smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsChartLoc.lean#L141-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsChartLoc.lean#L141-L148

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsChartLoc
import Theorems.hex_05.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sval_smul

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
open GlobalTheory GlobalTheory.GenericPoints
open GlobalTheory.FieldBaseChange GlobalTheory.Points GlobalTheory.TuplePoint
variable {R K : Type} [CommRing R] [IsLocalRing R] [Field K] {Y Z : Scheme.{0}} {L : LB Z}
omit [IsLocalRing R]

theorem GlobalTheory.GenericPoints.sval_smul {p : Y ⟶ Z} {m : ℕ} (π : Y ⟶ Sp R) (c : R)
    (s : SecOver π (LB.LinComb L (K := Fin 1) (fun _ => p) (fun _ => (m : ℤ)))) (y : Sp R ⟶ Y) (hy : y ≫ π = 𝟙 _)
    {j : L.ι} (hj : ⊤ ≤ (y ≫ p) ⁻¹ᵁ L.U j) :
    ArcPts.sval (L := L) (p := p) (m := m) (c • s : SecOver π _) y j = c * ArcPts.sval (L := L) (p := p) (m := m) s y j := by sorry
