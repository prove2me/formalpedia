-- Prove2me | solution 1 for GlobalTheory.WeilCube.commIsOf_of_isRatio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:43:28.248585+00:00
-- url     : https://prove2.me/submissions/e12018f0-337b-456b-a6bc-60f4ea1ef1a8

import Mathlib
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Theorems.hex_ba.hex_03.Thm_GlobalTheory_WeilCube_val_theta
import Theorems.hex_5d.hex_39.Thm_GlobalTheory_WeilCube_comm_alg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_cd.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_H1_val_constGen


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
open GlobalTheory.WeilCube
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {Lr : RigLB A} (c : CubicalStr A Lr)
namespace GlobalTheory.WeilCube
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) {k : ℕ} {T : Over S}
    (θx θy : ThetaGrp A Lr.L k T) (hx : θx.pt ^ k = 1) (hy : θy.pt ^ k = 1) {e : Γ(T.left, ⊤)ˣ}
    (he : IsRatio c k θx.pt θy.pt e) : CommIsOf A Lr.L k θx θy e := by
  refine corr_of_val Lr.isLB fun y J hJ => ?_
  have a₁ := val_theta c hG hA θx hx (𝟙 _) y J hJ
  have a₂ := val_theta c hG hA θy hy (translT A θx.pt) y J hJ
  have a₃ := val_theta c hG hA θy hy (𝟙 _) y J hJ
  have a₄ := val_theta c hG hA θx hx (translT A θy.pt) y J hJ
  have tf : ∀ x : T ⟶ A, translT A x ≫ fst T A = fst T A := fun x => lift_fst _ _
  have ts : ∀ x : T ⟶ A, translT A x ≫ snd T A = (fst T A ≫ x) * snd T A := fun x => lift_snd _ _
  rw [Category.id_comp, Category.id_comp, Category.id_comp, Over.id_left] at a₁ a₃
  rw [← Category.assoc, tf, ts] at a₂ a₄
  refine ((val_mul hJ _ _ _).trans (congrArg (val θx.φ (𝟙 _) y J * ·) (val_pull hJ _ _ _))).trans
    (Eq.trans ?_ ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans
      (congrArg (val θy.φ (𝟙 _) y J * ·) (val_pull hJ _ _ _))) (val_constGen _ _ _ _ _))).symm)
  rw [Category.id_comp, Category.id_comp, Category.id_comp, a₁, a₂, a₃, a₄]
  exact comm_alg (isCub_cubV c hJ) (by rw [← MonObj.comp_pow, hx, MonObj.comp_one])
    (by rw [← MonObj.comp_pow, hy, MonObj.comp_one]) _ _ _ _ (he _ (fst T A) y J hJ)
end GlobalTheory.WeilCube
