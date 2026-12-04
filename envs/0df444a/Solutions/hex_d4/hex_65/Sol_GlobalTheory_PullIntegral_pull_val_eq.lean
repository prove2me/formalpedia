-- Prove2me | solution 1 for GlobalTheory.PullIntegral.pull_val_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:08:34.22695+00:00
-- url     : https://prove2.me/submissions/f8fe3f12-8ced-4599-ba74-e250cb83503b

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_d8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfPullAl
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_ca.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ppow
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_b2.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pull_val
import Theorems.hex_3c.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_pow
import Theorems.hex_ad.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_ros
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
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
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PullIntegral
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {V : Type} [CommRing V] [IsDomain V]
variable [IsDiscreteValuationRing V] {D : DegData V (maximalIdeal V)} {F : Type} [Field F]
  [Algebra (FractionRing V) F] {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X]
set_option maxHeartbeats 800000
namespace GlobalTheory.PullIntegral
theorem _root_.solution (hG : GlobalFnsSt) (oa : D.toPre.OAct O) (a : O) (N k : ℕ) (χ : D.toPre.X)
    (X : LB.Gen (LB.LinComb D.toPre.P.L (K := Fin 2) ![𝟙 D.toPre.P.A.left, (oa.onB.act a).left]
      ![((1 * (N + 1) : ℕ) : ℤ), -((1 : ℕ) : ℤ)])) (hX : X.IsGen)
    (nX : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ X (eSec D.toPre.P.A))
      (GeneratorPullback.powGen D.toPre.P.L _ _ D.toPre.rig (1 * (N + 1 - 1))))
    (u₁ : LB.Gen (LB.LinComb D.toPre.P.L (rosatiφ D.toPre.P.A (oa.onB.act (star a)) (oa.onB.act a)) rosatiε))
    (hu₁ : u₁.IsGen)
    (n₁ : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ u₁ (zero2 D.toPre.P.A)) (LB.oneGen D.toPre.P.L))
    (u : LB.Gen (LB.LinComb D.toPre.P.L (pullφ D F oa a χ) (pullε k (N + 1)))) (hu : u.IsGen)
    (hc : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ u (DegPre.zF D.toPre F).left)
      (LB.pullGen D.toPre.P.L _ _ (GeneratorPullback.powGen D.toPre.P.L _ _ D.toPre.rigK (k * (N + 1 - 1))) (jFK (R := V) F)))
    {z : (DegPre.BF D.toPre F).left} {J} (hJ : Good D.toPre.P.L z J) :
    val u (𝟙 _) z J = val X (DegPre.prB D.toPre F).left z J ^ k *
      val (LB.pullGen D.toPre.P.L _ _ u₁ (lift (toUnit D.toPre.P.A ≫ D.toPre.c χ) (𝟙 D.toPre.P.A)).left)
        (DegPre.prB D.toPre F).left z J := by
  obtain ⟨s, hs, vs⟩ := exists_gen D.toPre.P.isLB (K' := Fin 3)
    (φ' := ![(𝟙 D.toPre.P.A : D.toPre.P.A ⟶ D.toPre.P.A).left, (oa.onB.act a).left,
      (1 : D.toPre.P.A ⟶ D.toPre.P.A).left]) (ε' := ![(N + 1 : ℕ), -1, -(N : ℤ)]) (fun U _ h => by
      refine (prod_sum₂ (K := Fin 2) (K' := PUnit) (U := U) _ (Fin.prod_univ_two _)
        (prod_neg _ _ (ppow _ _ N (c := h (1 : D.toPre.P.A ⟶ D.toPre.P.A).left)
          ((Fintype.prod_unique _).trans (zpow_one _))))).trans ?_
      rw [Fin.prod_univ_three]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_zpow, ofMul_pow, Sum.elim_inl, Matrix.cons_val, Over.id_left,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      module)
    (LB.mulGen D.toPre.P.L _ _ _ _ X (LB.invGen D.toPre.P.L _ _ (GeneratorPullback.powGen D.toPre.P.L _ _
      (LB.pullGen D.toPre.P.L (fun _ : PUnit => eSec D.toPre.P.A) (fun _ => 1) D.toPre.rig D.toPre.P.A.hom) N)))
    (mulGen_isGen _ _ _ _ _ _ _ hX (invGen_isGen _ _ _ _
      (powGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ D.toPre.rig_gen _) _)))
  have vs' : ∀ (Z : Scheme.{0}) (r : Z ⟶ D.toPre.P.A.left) (z : Z) (J), Good D.toPre.P.L z J → val s r z J =
      val X r z J * (val (L := D.toPre.P.L) (φ := fun _ : PUnit => eSec D.toPre.P.A) (ε := fun _ => 1) D.toPre.rig
        (r ≫ D.toPre.P.A.hom) z J ^ N)⁻¹ :=
    fun Z r z J hJ => by rw [vs Z r z J hJ, val_mul hJ, val_inv, val_pow, val_pull hJ]
  have s₁ : ∀ (T : Over (Sp V)) (z : T.left) (J), Good D.toPre.P.L z J →
      val s (1 : T ⟶ D.toPre.P.A).left z J = 1 := fun T z J hJ => by
    have e := val_corr hJ nX T.hom
    rw [val_pull hJ] at e
    have e' : val X (1 : T ⟶ D.toPre.P.A).left z J = val (L := D.toPre.P.L) (φ := fun _ : PUnit => eSec D.toPre.P.A)
        (ε := fun _ => 1) D.toPre.rig T.hom z J ^ N := e.trans ((val_pow _ _ _ _ _).trans (by simp))
    rw [vs' _ _ z J hJ, Over.w (1 : T ⟶ D.toPre.P.A), e', mul_inv_cancel]
  have H := pull_val hG oa a N k χ u₁ hu₁ n₁ s hs s₁ u hu hc (𝟙 _) hJ
  have e₁ : val D.toPre.rigK ((fst (TF (R := V) F) D.toPre.P.A).left ≫ jFK (R := V) F) z J =
      val (L := D.toPre.P.L) (φ := fun _ : PUnit => eSec D.toPre.P.A) (ε := fun _ => 1) D.toPre.rig
        ((DegPre.prB D.toPre F).left ≫ D.toPre.P.A.hom) z J :=
    (val_pull hJ _ _ _).trans (congrArg (fun q => val _ q z J) ((Category.assoc _ _ _).trans
      ((Over.w (fst (TF (R := V) F) D.toPre.P.A)).trans (Over.w (DegPre.prB D.toPre F)).symm)))
  have e₂ := val_ros u₁ (DegPre.prB D.toPre F) hJ (cP D.toPre _ χ) (𝟙 D.toPre.P.A)
  rw [comp_cP, Category.comp_id] at e₂
  rw [Category.id_comp, Category.id_comp, e₁, vs' _ _ z J hJ, ← e₂] at H
  refine H.trans ?_
  rw [mul_pow, inv_pow, ← pow_mul, mul_comm N k, mul_right_comm, inv_mul_cancel_right]
  rfl
end GlobalTheory.PullIntegral
