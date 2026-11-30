-- Prove2me | solution 1 for GlobalTheory.ThickIso.Rel.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:15:54.443767+00:00
-- url     : https://prove2.me/submissions/bedb295e-b605-4b9b-b337-51f3d192cd0d

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPull
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
import Theorems.hex_71.hex_82.Thm_GlobalTheory_ThickIso_abHom_mul
import Theorems.hex_60.hex_f2.Thm_GlobalTheory_ThickIso_cPoint_comp_abHom
import Theorems.hex_58.hex_3e.Thm_GlobalTheory_ThickIso_cub_lam
import Theorems.hex_6a.hex_24.Thm_P2M_GlobalTheory_ThickIso_prod_lam__77bebc5c0d33
import Theorems.hex_7c.hex_ce.Thm_GlobalTheory_ThickIso_alg_mul
import Theorems.hex_62.hex_1e.Thm_GlobalTheory_TorusCoord_im_mul
import Theorems.hex_ba.hex_cf.Thm_GlobalTheory_TorusCoord_val_t_mul_points
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThickIso
open GlobalTheory.TorusCoord GlobalTheory.TorusCoordPull
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegPre R}
variable (hD : IsPullDeg (RingHom.id R) D D')
variable {e : ℕ} {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  (g : GtCoord I D e G) (g' : GtCoord I D' e G')
variable {hD g g'}
namespace GlobalTheory.ThickIso
namespace Rel
theorem _root_.solution (hG : GlobalFnsSt) {T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))}
    {x' y' : T ⟶ thickObj R I e G'} {x y : T ⟶ thickObj R I e G} (h₁ : Rel hD g g' x'.left x.left)
    (h₂ : Rel hD g g' y'.left y.left) : Rel hD g g' (x' * y').left (x * y).left := by
  refine ⟨?_, ?_⟩
  · have hm : TorusCoord.im g' (x' * y') ≫ abHom hD = TorusCoord.im g (x * y) := by
      rw [im_mul, im_mul, abHom_mul, Rel.im h₁, Rel.im h₂]
    have := congrArg Over.Hom.left hm
    simpa [TorusCoord.im, abHom_left, Category.assoc] using this
  · intro χ w J J' hJ hJ'
    have a1 := val_t_mul_points g hG (hD.xe χ) x y w J hJ
    have a2 := val_t_mul_points g' hG χ x' y' w J' hJ'
    have e1 := h₁.2 χ w J J' hJ hJ'
    have e2 := h₂.2 χ w J J' hJ hJ'
    rw [prod_lam' x' χ w J J'] at e1
    rw [prod_lam' y' χ w J J'] at e2
    rw [prod_lam' (x' * y') χ w J J']
    refine alg_mul a1 a2 e1 e2 ?_
    have hcub := cub_lam hD hG hJ hJ' (TorusCoord.im g' x') (TorusCoord.im g' y') (cP D' _ χ)
    rw [Rel.im h₁, Rel.im h₂, cPoint_comp_abHom, ← im_mul] at hcub
    unfold cubeVal
    rw [(isCub_cubV D.cub hJ).s01, (isCub_cubV D.cub hJ).s12, (isCub_cubV D'.cub hJ').s01,
      (isCub_cubV D'.cub hJ').s12]
    exact hcub
end Rel
end GlobalTheory.ThickIso
