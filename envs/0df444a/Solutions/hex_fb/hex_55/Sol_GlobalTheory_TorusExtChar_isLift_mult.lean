-- Prove2me | solution 1 for GlobalTheory.TorusExtChar.isLift_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:39:38.173547+00:00
-- url     : https://prove2.me/submissions/3c8c810e-88cd-46cf-a670-8dbbc82f0bf2

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtensionComplexPointsEqCharacters
import Theorems.hex_eb.hex_81.Thm_GlobalTheory_TorusExtChar_isLift_gt
import Theorems.hex_0c.hex_b2.Thm_GlobalTheory_TorusExtChar_lift_left
import Theorems.hex_02.hex_77.Thm_GlobalTheory_FrameValue_isLift_cube
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
noncomputable section
open GlobalTheory GlobalTheory.TorusExtChar
open CubeValues SymmetricSemicharacter FrameValue
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
variable {D : Out.DegPre ℂ} {g : ℕ} (u : HolUnif D.P.A D.P.L g)
variable {u} {ct : D.X →+ (Fin g → ℂ)}
namespace GlobalTheory.TorusExtChar
theorem _root_.solution (hc : ∀ x, u.ex (ct x) = D.c x) (z : Fin g → ℂ) (x x' : D.X) :
    IsLift u (Y := Sp ℂ) (Sum.elim (Out.DegPre.gtφ D ℂ (pt u z) (x + x'))
      (fun k => (lift (Out.DegPre.cF D ℂ x) (lift (Out.DegPre.cF D ℂ x') (pt u z))).left ≫ thφ D.P.A (x3 D.P.A) k))
      (𝟙 _) (Sum.elim ![ct (x + x') + z, ct (x + x'), z, 0] (cubeLift ![ct x, ct x', z])) := by
  rintro (k | k)
  · exact isLift_gt hc z _ k
  · exact (Category.id_comp _).trans ((congrArg (· ≫ _) (lift_left hc z x x')).trans (isLift_cube u _ k))
end GlobalTheory.TorusExtChar
