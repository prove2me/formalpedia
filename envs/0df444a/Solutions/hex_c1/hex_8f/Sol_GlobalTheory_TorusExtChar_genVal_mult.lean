-- Prove2me | solution 1 for GlobalTheory.TorusExtChar.genVal_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:09:32.130936+00:00
-- url     : https://prove2.me/submissions/e4040284-9927-4269-ad93-3159f808e108

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtensionComplexPointsEqCharacters
import Theorems.hex_0c.hex_b2.Thm_GlobalTheory_TorusExtChar_lift_left
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_FrameValue_genVal_cube_of_face
import Theorems.hex_c7.hex_c6.Thm_GlobalTheory_FrameValue_genVal_mul
import Theorems.hex_46.hex_1d.Thm_GlobalTheory_FrameValue_genVal_pull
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
theorem _root_.solution {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ} (h : u.IsAH Hm χ) (hc : ∀ x, u.ex (ct x) = D.c x)
    (z : Fin g → ℂ) (x x' : D.X) (t : LB.Gen (LB.LinComb D.P.L (Out.DegPre.gtφ D ℂ (pt u z) (x + x')) Out.DegPre.gtε)) :
    genVal u D.P.isLB (Y := Sp ℂ) (LB.mulGen D.P.L _ _ _ _ t
      (Out.DegPre.cubAt D ℂ (Out.DegPre.cF D ℂ x) (Out.DegPre.cF D ℂ x') (pt u z))) (𝟙 _)
      (Sum.elim ![ct (x + x') + z, ct (x + x'), z, 0] (cubeLift ![ct x, ct x', z])) =
      genVal u D.P.isLB (Y := Sp ℂ) t (𝟙 _) ![ct (x + x') + z, ct (x + x'), z, 0] := by
  refine (genVal_mul D.P.isLB _ _ _ _).trans ((congrArg₂ (· * ·) rfl ?_).trans (_root_.mul_one _))
  refine (genVal_pull D.P.isLB _ _ _ _).trans ?_
  refine Eq.trans ?_ (genVal_cube_of_face D.P.isLB h D.cub.t D.cub.isGen (D.cub.face 0) ![ct x, ct x', z])
  exact congrArg (fun q => genVal u D.P.isLB (φ := thφ D.P.A (x3 D.P.A)) (ε := thε) D.cub.t q (cubeLift ![ct x, ct x', z]))
    ((Category.id_comp _).trans (lift_left hc z x x'))
end GlobalTheory.TorusExtChar
