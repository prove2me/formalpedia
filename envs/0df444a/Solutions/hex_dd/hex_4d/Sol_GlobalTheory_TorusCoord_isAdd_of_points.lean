-- Prove2me | solution 1 for GlobalTheory.TorusCoord.isAdd_of_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:23:37.812804+00:00
-- url     : https://prove2.me/submissions/a22fb625-3d42-4fe7-b642-0b11b291ab10

import Mathlib
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_b3.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ESecStruct
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Theorems.hex_62.hex_1e.Thm_GlobalTheory_TorusCoord_im_mul
import Theorems.hex_be.hex_63.Thm_GlobalTheory_TorusCoord_t_mul_points
import Theorems.hex_4c.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_DVR_corr_mulGen
import Theorems.hex_12.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_corr_pullGen_of_eq
import Theorems.hex_a2.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_DVR_corr_symm
import Theorems.hex_8b.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_DVR_corr_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusCoord
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (g : GtCoord I D e G)
namespace GlobalTheory.TorusCoord
theorem _root_.solution (hGF : GlobalFnsSt) {T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))}
    (x x' : T ⟶ thickObj R I e G) (p p' p'' : GtPt D ((Over.map (thick R I e)).obj T))
    (hb : p.b = (Over.map (thick R I e)).map x ≫ g.pG)
    (hs : ∀ χ, LB.Gen.Corr D.P.L _ _ _ _ (p.s χ) (LB.pullGen D.P.L _ _ (g.t χ) x.left))
    (hb' : p'.b = (Over.map (thick R I e)).map x' ≫ g.pG)
    (hs' : ∀ χ, LB.Gen.Corr D.P.L _ _ _ _ (p'.s χ) (LB.pullGen D.P.L _ _ (g.t χ) x'.left))
    (hb'' : p''.b = (Over.map (thick R I e)).map (x * x') ≫ g.pG)
    (hs'' : ∀ χ, LB.Gen.Corr D.P.L _ _ _ _ (p''.s χ) (LB.pullGen D.P.L _ _ (g.t χ) (x * x').left)) :
    GtPt.IsAdd p p' p'' := by
  refine ⟨?_, fun χ => ?_⟩
  · rw [hb, hb', hb'']
    exact im_mul g x x'
  · refine DVR.corr_trans D.P.isLB (DVR.corr_mulGen (hs'' χ)
      (DVR.corr_pullGen_of_eq (φ := thφ D.P.A (x3 D.P.A)) (ε := thε) D.cub.t D.cub.isGen _ _ ?_))
      (DVR.corr_trans D.P.isLB (t_mul_points g hGF x x' χ)
        (DVR.corr_symm (DVR.corr_mulGen (hs χ) (hs' χ))))
    rw [hb, hb']
end GlobalTheory.TorusCoord
