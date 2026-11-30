-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.exists_pullGenB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:57:04.722446+00:00
-- url     : https://prove2.me/submissions/2c1ee477-a933-4afa-aaf4-1ed373a02641

import Definitions.hex_9e.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullbackValuationInvarianceOf
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Theorems.hex_3c.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_pow
import Theorems.hex_ca.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ppow
import Theorems.hex_11.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ros_right_one
import Theorems.hex_69.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_sq
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_3e.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ros
import Theorems.hex_68.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_ros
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O D.X]
set_option maxHeartbeats 800000
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (hG : GlobalFnsSt) (oa : D.OAct O) (w0 : O) (hw : TraceFormTwistIso D oa w0) (a : O) (N : ℕ) (hN : 1 ≤ N)
    (haa : star a * a = (N : O)) (k : ℕ) (χ : D.X) :
    ∃ e : LB.Gen (LB.LinComb D.P.L (K := Fin 8) ![D.famφB (star a • χ) 0, D.famφB (star a • χ) 1, D.famφB (star a • χ) 2,
        D.famφB (star a • χ) 3, (oa.onB.act a).left ≫ D.famφB χ 0, (oa.onB.act a).left ≫ D.famφB χ 1,
        (oa.onB.act a).left ≫ D.famφB χ 2, (oa.onB.act a).left ≫ D.famφB χ 3]
        ![((k * N : ℕ) : ℤ) - 1, 1, -1, 1, -((k : ℤ) - 1), -1, 1, -1]), e.IsGen ∧
      ∀ (T : Over (Sp R)) (z : T.left) (J), Good D.P.L z J →
        val e (1 : T ⟶ D.P.A).left z J = val (L := D.P.L) (φ := fun _ : PUnit => eSec D.P.A) (ε := fun _ => 1) D.rig
          T.hom z J ^ (k * (N - 1)) := by
  obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have := oa.onB.hom a
  have := oa.onB.hom (star a)
  have hr := oa.onB.rosati (star a)
  rw [star_star] at hr
  obtain ⟨u₁, hu₁, n₁⟩ := exists_ros hG D.P.isAb D.P.isLB _ _ hr
  obtain ⟨s, hs, s₁⟩ := exists_sq hG oa w0 hw a N haa
  let g := oa.onB.act a
  let f := oa.onB.act (star a)
  let x : D.P.A ⟶ D.P.A := 𝟙 _
  have cf : cP D D.P.A (star a • χ) = cP D D.P.A χ ≫ f := by rw [cP, oa.c_lin, ← Category.assoc]; rfl
  obtain ⟨e, he, ve⟩ := exists_gen D.P.isLB (K' := Fin 8) (φ' := ![D.famφB (star a • χ) 0, D.famφB (star a • χ) 1,
      D.famφB (star a • χ) 2, D.famφB (star a • χ) 3, g.left ≫ D.famφB χ 0, g.left ≫ D.famφB χ 1, g.left ≫ D.famφB χ 2,
      g.left ≫ D.famφB χ 3]) (ε' := ![((k * (N + 1) : ℕ) : ℤ) - 1, 1, -1, 1, -((k : ℤ) - 1), -1, 1, -1]) (fun U _ h => by
      refine (prod_sum₂ (K := Fin 3 ⊕ Fin 6) (K' := PUnit) (U := U) _
        (prod_sum₂ (K := Fin 3) (K' := Fin 6) (U := U) _ (ppow _ _ k rfl) (prod_ros f g (cP D _ χ) x h))
        (ppow _ _ (k * N) (c := h (1 : D.P.A ⟶ D.P.A).left) ((Fintype.prod_unique _).trans (zpow_one _)))).trans ?_
      have a₁ : D.famφB (star a • χ) 1 = ((cP D D.P.A χ ≫ f) * x).left := congrArg (fun q => q.left)
        ((mul_comm x (cP D D.P.A (star a • χ))).trans (by rw [cf]))
      have a₂ : D.famφB (star a • χ) 2 = (cP D D.P.A χ ≫ f).left := congrArg (fun q => q.left) cf
      have a₃ : g.left ≫ D.famφB χ 1 = (cP D D.P.A χ * (x ≫ g)).left := congrArg (fun q => q.left)
        ((MonObj.comp_mul g x (cP D D.P.A χ)).trans (by rw [comp_cP, mul_comm, Category.comp_id, Category.id_comp]))
      have a₄ : g.left ≫ D.famφB χ 2 = (cP D D.P.A χ).left := congrArg (fun q => q.left) (comp_cP D g χ)
      have a₅ : g.left ≫ D.famφB χ 3 = (1 : D.P.A ⟶ D.P.A).left :=
        congrArg (fun q : D.P.A ⟶ D.P.A => q.left) (MonObj.comp_one (M := D.P.A) g)
      have a₆ : g.left ≫ D.famφB χ 0 = g.left := Category.comp_id _
      have a₇ : D.famφB (star a • χ) 0 = x.left := rfl
      have a₈ : D.famφB (star a • χ) 3 = (1 : D.P.A ⟶ D.P.A).left := rfl
      have a₉ : x ≫ g = g := Category.id_comp _
      rw [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, Fin.prod_univ_eight, Fin.prod_univ_three]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_zpow, ofMul_pow, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val]
      push_cast
      module)
    (LB.mulGen D.P.L _ _ _ _ (LB.mulGen D.P.L _ _ _ _ (GeneratorPullback.powGen D.P.L _ _ s k)
      (LB.pullGen D.P.L _ _ u₁ (lift (cP D _ χ) x).left))
      (GeneratorPullback.powGen D.P.L _ _ (LB.pullGen D.P.L (fun _ : PUnit => eSec D.P.A) (fun _ => 1) D.rig D.P.A.hom) (k * N)))
    (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ (powGen_isGen _ _ _ _ hs _) (pullGen_isGen _ _ _ _ hu₁ _))
      (powGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ D.rig_gen _) _))
  refine ⟨e, he, fun T z J hJ => ?_⟩
  have b₁ := ros_right_one hG u₁ hu₁ n₁ hJ (cP D _ χ) x (Category.comp_id _)
  rw [ve _ _ z J hJ, val_mul hJ, val_mul hJ, val_pow, val_pow, s₁ T z J hJ, b₁, val_pull hJ, Over.w (1 : T ⟶ D.P.A), one_pow,
    _root_.one_mul, _root_.one_mul]
  rfl
end ReciprocityTheory.ChartRestriction.G.DVR
