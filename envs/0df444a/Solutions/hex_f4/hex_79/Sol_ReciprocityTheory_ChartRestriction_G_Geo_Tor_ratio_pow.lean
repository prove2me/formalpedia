-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.ratio_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:48:29.616646+00:00
-- url     : https://prove2.me/submissions/b194807c-8ce8-4d0d-ae92-a999285dea9a

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_50.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique__84c95b4ccdb0
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
attribute [local semireducible] cubG cubφ cubε

namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hp : Function.Surjective (powObj A 3).hom.appTop.hom) {M : LB A.left} (hM : M.IsLB) {K K' : Type}
    [Fintype K] [Fintype K'] {φ : K → ((powObj A 3).left ⟶ A.left)} {ε : K → ℤ} {φ' : K' → ((powObj A 3).left ⟶ A.left)}
    {ε' : K' → ℤ} (hF : FormEq φ' ε' φ ε) {u : LB.Gen (LB.LinComb M φ ε)} {u' : LB.Gen (LB.LinComb M φ' ε')} (hu : u.IsGen)
    (hu' : u'.IsGen) {T : Over S} (x x' y : T ⟶ A) {z : T.left} {J} (hJ : Good M z J) :
    val u (tup x x' y).left z J * val u' (tup (1 : T ⟶ A) 1 1).left z J =
      val u' (tup x x' y).left z J * val u (tup (1 : T ⟶ A) 1 1).left z J := by
  let n : powObj A 3 ⟶ powObj A 3 := tup 1 1 1
  have hn : ∀ {T : Over S} (ρ : T ⟶ powObj A 3), ρ.left ≫ n.left = (tup (1 : T ⟶ A) 1 1).left := fun {T} ρ =>
    congrArg (fun q : T ⟶ powObj A 3 => q.left) ((comp_lift _ _ _).trans (congrArg₂ lift (MonObj.comp_one _)
      ((comp_lift _ _ _).trans (congrArg₂ lift (MonObj.comp_one _) ((comp_lift _ _ _).trans
        (congrArg₂ lift (MonObj.comp_one _) (toUnit_unique _ _)))))))
  have key := gen_unique' hM (fun U _ h => (prod_sum₂ (K := K') (K' := K) (U := U) _ (hF U h)
      (c' := ∏ k, h (n.left ≫ φ k) ^ ε k) rfl).trans (prod_sum₂ (K := K) (K' := K') (U := U) _ rfl
      (hF U fun q => h (n.left ≫ q))).symm) (powObj A 3).hom (tup (1 : 𝟙_ (Over S) ⟶ A) 1 1).left (Over.w _) hp
    (mulGen_isGen _ _ _ _ _ _ _ hu (pullGen_isGen _ _ _ _ hu' n.left))
    (mulGen_isGen _ _ _ _ _ _ _ hu' (pullGen_isGen _ _ _ _ hu n.left)) (fun w I hI => by
      have e := hn (tup (1 : 𝟙_ (Over S) ⟶ A) 1 1)
      exact ((val_mul hI _ _ _).trans (congrArg₂ (· * ·) rfl ((val_pull hI _ _ _).trans (congrArg (val u' · w I) e)))).trans
        ((mul_comm _ _).trans ((val_mul hI _ _ _).trans (congrArg₂ (· * ·) rfl ((val_pull hI _ _ _).trans
          (congrArg (val u · w I) e)))).symm)) _ (tup x x' y).left z J hJ
  rwa [val_mul hJ, val_mul hJ, val_pull hJ, val_pull hJ, hn] at key
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
