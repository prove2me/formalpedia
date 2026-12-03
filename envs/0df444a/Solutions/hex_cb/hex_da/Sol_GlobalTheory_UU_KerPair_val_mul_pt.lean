-- Prove2me | solution 1 for GlobalTheory.UU.KerPair.val_mul_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:29:30.089159+00:00
-- url     : https://prove2.me/submissions/966bdf5e-f2bd-4642-a9b8-098ec72fc7a0

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_36.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilOfGen
import Theorems.hex_b5.hex_ac.Thm_GlobalTheory_UU_KerPair_prod_tr_one
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_6a.hex_ae.Thm_GlobalTheory_WeilCube_surj_fst
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_d0.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__944b82dcaa95
import Theorems.hex_50.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique__84c95b4ccdb0
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.KerPair
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B] {L : RigLB B} (c : CubicalStr B L)
  {T : Over S} {x : T ⟶ B}
namespace GlobalTheory.UU.KerPair
theorem _root_.solution (hG : GlobalFnsSt) (hB : IsAbelianScheme B) (u : LB.Gen (LB.LinComb L.L (trφ x) ![1, -1]))
    (hu : u.IsGen) (a b : T ⟶ B) (z : T.left) (J) (hJ : Good L.L z J) :
    val u (lift (𝟙 T) (a * b)).left z J * val u (lift (𝟙 T) (1 : T ⟶ B)).left z J =
      cubV c z J x a b * val u (lift (𝟙 T) a).left z J * val u (lift (𝟙 T) b).left z J := by
  let p := fst T B
  let q := snd T B
  let uu := fun w : T ⊗ B ⟶ B => LB.pullGen L.L _ _ u (lift p w).left
  have gu : ∀ w, (uu w).IsGen := fun w => DVR.pullGen_isGen _ _ _ _ hu _
  have vu : ∀ {T' : Over S} (σ : T' ⟶ T ⊗ B) {z : T'.left} {J}, Good L.L z J → ∀ w,
      val (uu w) σ.left z J = val u (lift (σ ≫ p) (σ ≫ w)).left z J := fun σ z J hJ w =>
    (val_pull hJ _ _ _).trans (by rw [← Over.comp_left, comp_lift])
  let t₁ := LB.mulGen L.L _ _ _ _ (uu ((p ≫ a) * q)) (uu 1)
  let t₂ := LB.mulGen L.L _ _ _ _ (LB.mulGen L.L _ _ _ _
    (LB.pullGen L.L (thφ B (x3 B)) thε c.t (lift (p ≫ x) (lift (p ≫ a) q)).left) (uu (p ≫ a))) (uu q)
  have ev : ∀ (w : T ⟶ B) {z : T.left} {J}, Good L.L z J →
      val t₁ (lift (𝟙 T) w).left z J =
        val u (lift (𝟙 T) (a * w)).left z J * val u (lift (𝟙 T) (1 : T ⟶ B)).left z J ∧
      val t₂ (lift (𝟙 T) w).left z J =
        cubV c z J x a w * val u (lift (𝟙 T) a).left z J * val u (lift (𝟙 T) w).left z J := fun w z J hJ => by
    have hp : lift (𝟙 T) w ≫ p = 𝟙 T := lift_fst _ _
    have hq : lift (𝟙 T) w ≫ q = w := lift_snd _ _
    have hp' : ∀ v : T ⟶ B, lift (𝟙 T) w ≫ p ≫ v = v := fun v => by rw [← Category.assoc, hp, Category.id_comp]
    constructor
    · refine ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (vu _ hJ _) (vu _ hJ _))).trans ?_
      rw [MonObj.comp_mul, MonObj.comp_one, hp, hq, hp']
    · refine ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·)
        (val_cub c _ hJ _ _ _) (vu _ hJ _))) (vu _ hJ _))).trans ?_
      rw [hp, hq, hp', hp']
  refine (ev b hJ).1.symm.trans (Eq.trans ?_ (ev b hJ).2)
  refine gen_unique' L.isLB (fun V _ k => ?_) p.left (lift (𝟙 T) (1 : T ⟶ B)).left
    (by rw [← Over.comp_left, lift_fst, Over.id_left]) (WeilCube.surj_fst hG hB T)
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (gu _) (gu _))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.pullGen_isGen _ _ _ _ c.isGen _) (gu _)) (gu _))
    (fun y I hI => ?_) _ _ z J hJ
  · refine (DVR.prod_sum₂ (K := thK ⊕ Fin 2) (K' := Fin 2) (U := V) _
      (DVR.prod_sum₂ (K := thK) (K' := Fin 2) (U := V) _ (prod_cub (p ≫ x) (p ≫ a) q k) (prod_tr_one p (p ≫ a) k))
      (prod_tr_one p q k)).trans (Eq.trans ?_
      (DVR.prod_sum₂ (K := Fin 2) (K' := Fin 2) (U := V) _ (prod_tr_one p ((p ≫ a) * q) k) (prod_tr_one p 1 k)).symm)
    rw [_root_.mul_one, ← _root_.mul_assoc (p ≫ x)]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · refine (ev 1 hI).1.trans (Eq.trans ?_ (ev 1 hI).2.symm)
    rw [_root_.mul_one, (isCub_cubV c hI).face₃, _root_.one_mul]
end GlobalTheory.UU.KerPair
