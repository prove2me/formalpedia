-- Prove2me | solution 1 for GlobalTheory.T.isGrpPullback_thickening_of_carries_torusCoordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:53:11.988487+00:00
-- url     : https://prove2.me/submissions/770ba19c-184e-441d-8019-0e524319aac9

import Mathlib
import Definitions.hex_99.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackThickeningOfCarriesTorusCoordinates
import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullPt
import Definitions.hex_1f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCocycleUnit
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_52.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackThickeningOfCarriesTorusCoordinatesStatement
import Theorems.hex_ff.hex_40.Thm_GlobalTheory_FormalModel_isGrpPullback_of_carries
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {ρ : R →+* R'} {D : DegPre R} {I : Ideal R'} {E : DegData R' I} (hE : IsPullDeg ρ D E.toPre) {A' : PolAV (Sp (FractionRing R'))} {G' : Over (Sp R')} [GrpObj G'] [IsCommMonObj G'] (U : UnifPre I E A' G') (Y : Ext D) {e : ℕ} {φ : (thickObj R' I e G').left ⟶ Y.H.left}, GlobalTheory.FormalModel.Carries hE (U.gt e) (Y.Φ Y.H (𝟙 Y.H)) φ → IsGrpPullback (thickObj R' I e G') Y.H (thick R' I e ≫ spMap ρ) φ := by
  first | exact @GlobalTheory.FormalModel.isGrpPullback_of_carries | exact GlobalTheory.FormalModel.isGrpPullback_of_carries | (intros; apply GlobalTheory.FormalModel.isGrpPullback_of_carries <;> assumption)
end _root_.GlobalTheory.T
