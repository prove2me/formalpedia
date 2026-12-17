-- Prove2me | Theorems.hex_2f.hex_39.Thm_P2M_GlobalTheory_FormalModel_Carries_isGrpPullback__3742e1f012b5
-- name    : P2M_GlobalTheory_FormalModel_Carries_isGrpPullback__3742e1f012b5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:19:58.506258+00:00
-- url     : https://prove2.me/theorems/2f395ed9-8d06-5de4-b8ce-4a97cc2724ef
-- title:
--   P2 M Global Theory Formal Model Carries is Grp Pullback  3742e1f012b5: P2 M Global Theory Formal Model Carries is Grp Pullback  3742e1f012b5
-- statement:
--   The P2 M Global Theory Formal Model Carries is Grp Pullback  3742e1f012b5 construction uses the P2 M Global Theory Formal Model Carries is Grp Pullback  3742e1f012b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGrpPullbackThickeningOfCarriesTorusCoordinates.lean#L70-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGrpPullbackThickeningOfCarriesTorusCoordinates.lean#L70-L94

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullPt
import Definitions.hex_1f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCocycleUnit
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieComb
import Definitions.hex_99.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackThickeningOfCarriesTorusCoordinates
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
noncomputable section
open GlobalTheory GlobalTheory.FormalModel
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorusModel GlobalTheory.ConstLin
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {ρ : R →+* R'} {D : DegPre R}
  {I : Ideal R'} {E : DegData R' I} {hE : IsPullDeg ρ D E.toPre} {A' : PolAV (Sp (FractionRing R'))}
  {G' : Over (Sp R')} [GrpObj G'] [IsCommMonObj G'] {Y : Over (Sp R)}

theorem P2M_GlobalTheory_FormalModel_Carries_isGrpPullback__3742e1f012b5 [GrpObj Y] {Φ : ∀ T, (T ⟶ Y) ≃ GtPt D T} (hΦ : Represents Φ) (U : UnifPre I E A' G')
    {e : ℕ} {φ} (h : Carries hE (U.gt e) (Φ Y (𝟙 Y)) φ) :
    IsGrpPullback (thickObj R' I e G') Y (thick R' I e ≫ spMap ρ) φ := by sorry

alias «GlobalTheory».«FormalModel».«Carries».«isGrpPullback'» := P2M_GlobalTheory_FormalModel_Carries_isGrpPullback__3742e1f012b5
