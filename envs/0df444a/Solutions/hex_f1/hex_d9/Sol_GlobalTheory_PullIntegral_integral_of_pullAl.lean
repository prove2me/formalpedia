-- Prove2me | solution 1 for GlobalTheory.PullIntegral.integral_of_pullAl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:37:34.273992+00:00
-- url     : https://prove2.me/submissions/14f0c80a-f9e9-4c71-a997-ceb6b1d45335

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_d8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfPullAl
import Theorems.hex_c3.hex_b0.Thm_GlobalTheory_PullIntegral_sval_of_secScal
import Theorems.hex_c2.hex_34.Thm_GlobalTheory_PullIntegral_sec_ext_of_inj
import Theorems.hex_09.hex_3b.Thm_GlobalTheory_PullIntegral_prB_app_injective
import Theorems.hex_d4.hex_65.Thm_GlobalTheory_PullIntegral_pull_val_eq
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_ca.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ppow
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_3c.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_pow
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_68.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_ros
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec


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
theorem _root_.solution (hG : GlobalFnsSt) (oa : D.toPre.OAct O) (a : O) (N : ℕ) (hN : 0 < N)
    (X : LB.Gen (LB.LinComb D.toPre.P.L (K := Fin 2) ![𝟙 D.toPre.P.A.left, (oa.onB.act a).left]
      ![((1 * N : ℕ) : ℤ), -((1 : ℕ) : ℤ)])) (hX : X.IsGen)
    (nX : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ X (eSec D.toPre.P.A))
      (GeneratorPullback.powGen D.toPre.P.L _ _ D.toPre.rig (1 * (N - 1))))
    (u₁ : LB.Gen (LB.LinComb D.toPre.P.L (rosatiφ D.toPre.P.A (oa.onB.act (star a)) (oa.onB.act a)) rosatiε))
    (hu₁ : u₁.IsGen)
    (n₁ : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ u₁ (zero2 D.toPre.P.A)) (LB.oneGen D.toPre.P.L))
    (k : ℕ) (s : Fam D.toPre F k) (s'' : Fam D.toPre F (k * N)) (hP : PullAl D F oa a k N s s'') (c : V)
    (f'' : ∀ α : D.toPre.X, D.toPre.SecB (k * N) α) (f : ∀ α : D.toPre.X, D.toPre.SecB k α)
    (hf : ∀ α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre F α) (DegPre.famε k) (s.s α) (D.toPre.famφB α)
      (DegPre.famε k) (f α) (DegPre.prB D.toPre F).left (scal (DegPre.BF D.toPre F).hom c))
    (hf'' : ∀ α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre F α) (DegPre.famε (k * N)) (s''.s α) (D.toPre.famφB α)
      (DegPre.famε (k * N)) (f'' α) (DegPre.prB D.toPre F).left (scal (DegPre.BF D.toPre F).hom c)) :
    (∀ (χ : D.toPre.X) (Z : Scheme.{0}) (r : Z ⟶ D.toPre.P.A.left) (z : Z) (J), Good D.toPre.P.L z J →
      sval (f'' (star a • χ)) r z J = sval (f χ) (r ≫ (oa.onB.act a).left) z J * (val X r z J ^ k *
        val (LB.pullGen D.toPre.P.L _ _ u₁ (lift (toUnit D.toPre.P.A ≫ D.toPre.c χ) (𝟙 D.toPre.P.A)).left) r z J).val) ∧
    ∀ β : D.toPre.X, (∀ χ, β ≠ star a • χ) → ∀ j, (f'' β).f j = 0 := by
  obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have := oa.onB.hom a
  have := oa.onB.hom (star a)
  have inj := prB_app_injective D.toPre F
  refine ⟨fun χ => ?_, fun β hβ j => ?_⟩
  · obtain ⟨u, hu, hc, hrel⟩ := hP.1 χ
    let g := oa.onB.act a
    let g' := oa.onB.act (star a)
    let x : D.toPre.P.A ⟶ D.toPre.P.A := 𝟙 _
    have cf : cP D.toPre D.toPre.P.A (star a • χ) = cP D.toPre D.toPre.P.A χ ≫ g' := by
      rw [cP, oa.c_lin, ← Category.assoc]; rfl
    have he := mulGen_isGen _ _ _ _ _ _ _ (powGen_isGen _ _ _ _ hX k)
      (pullGen_isGen _ _ _ _ hu₁ (lift (cP D.toPre D.toPre.P.A χ) x).left)
    obtain ⟨σ, hσ⟩ := exists_sec D.toPre.P.isLB (φ' := D.toPre.famφB (star a • χ)) (ε' := DegPre.famε (k * (N + 1)))
      (fun U _ h => by
        refine (prod_sum₂ (K := Fin 4) (K' := Fin 2 ⊕ Fin 6) (U := U) _ (Fin.prod_univ_four _)
          (prod_sum₂ (K := Fin 2) (K' := Fin 6) (U := U) _ (ppow _ _ k (Fin.prod_univ_two _))
            (prod_ros g' g (cP D.toPre _ χ) x h))).trans ?_
        have a₁ : D.toPre.famφB (star a • χ) 1 = ((cP D.toPre D.toPre.P.A χ ≫ g') * x).left := congrArg (fun q => q.left)
          ((mul_comm x (cP D.toPre D.toPre.P.A (star a • χ))).trans (by rw [cf]))
        have a₂ : D.toPre.famφB (star a • χ) 2 = (cP D.toPre D.toPre.P.A χ ≫ g').left := congrArg (fun q => q.left) cf
        have a₃ : g.left ≫ D.toPre.famφB χ 1 = (cP D.toPre D.toPre.P.A χ * (x ≫ g)).left := congrArg (fun q => q.left)
          ((MonObj.comp_mul g x (cP D.toPre D.toPre.P.A χ)).trans
            (by rw [comp_cP, mul_comm, Category.comp_id, Category.id_comp]))
        have a₄ : g.left ≫ D.toPre.famφB χ 2 = (cP D.toPre D.toPre.P.A χ).left :=
          congrArg (fun q => q.left) (comp_cP D.toPre g χ)
        have a₅ : g.left ≫ D.toPre.famφB χ 3 = (1 : D.toPre.P.A ⟶ D.toPre.P.A).left :=
          congrArg (fun q : D.toPre.P.A ⟶ D.toPre.P.A => q.left) (MonObj.comp_one (M := D.toPre.P.A) g)
        have a₆ : g.left ≫ D.toPre.famφB χ 0 = g.left := Category.comp_id _
        have a₇ : D.toPre.famφB (star a • χ) 0 = x.left := rfl
        have a₈ : D.toPre.famφB (star a • χ) 3 = (1 : D.toPre.P.A ⟶ D.toPre.P.A).left := rfl
        have a₉ : x ≫ g = g := Category.id_comp _
        have a₀ : 𝟙 D.toPre.P.A.left = x.left := rfl
        rw [Fin.prod_univ_four]
        simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₀]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv, ofMul_zpow, ofMul_pow, DegPre.famε, Matrix.cons_val]
        push_cast
        module)
      (pullMulSec (f χ) g.left _ he)
    have hσ' : ∀ (Z : Scheme.{0}) (r : Z ⟶ D.toPre.P.A.left) (z : Z) (J), Good D.toPre.P.L z J →
        sval σ r z J = sval (f χ) (r ≫ (oa.onB.act a).left) z J * (val X r z J ^ k *
          val (LB.pullGen D.toPre.P.L _ _ u₁ (lift (toUnit D.toPre.P.A ≫ D.toPre.c χ) (𝟙 D.toPre.P.A)).left)
            r z J).val := fun Z r z J hJ => by
      rw [hσ Z r z J hJ, sval_pullMulSec _ _ _ _ _ z hJ, val_mul hJ, val_pow]; rfl
    have a₁ : (aF D F oa a).left ≫ (DegPre.prB D.toPre F).left = (DegPre.prB D.toPre F).left ≫ (oa.onB.act a).left :=
      congrArg (fun q => q.left) (lift_snd (fst _ _) (DegPre.prB D.toPre F ≫ oa.onB.act a))
    have E := sec_ext_of_inj D.toPre.P.isLB _ inj (s := f'' (star a • χ)) (s' := σ) fun y J hJ => by
      have e₁ := (secRel_iff D.toPre.P.isLB _ _ _ _ _ _ _ _ _ u).1 hrel _ (𝟙 _) y J hJ
      have e₂ := sval_of_secScal (hf χ) (aF D F oa a).left y hJ
      have e₃ : gs (aF D F oa a).left y ⊤ (scal (DegPre.BF D.toPre F).hom c) =
          gs (𝟙 _) y ⊤ (scal (DegPre.BF D.toPre F).hom c) :=
        (gs_pull _ (DegPre.BF D.toPre F).hom y ⊤ trivial _).trans (Eq.trans (by rw [Over.w, Category.id_comp])
          (gs_pull _ (DegPre.BF D.toPre F).hom y ⊤ trivial _).symm)
      rw [a₁, e₃] at e₂
      rw [Category.id_comp, pull_val_eq hG oa a N k χ X hX nX u₁ hu₁ n₁ u hu hc hJ] at e₁
      rw [sval_of_secScal (hf'' _) (𝟙 _) y hJ, hσ' _ _ y J hJ, Category.id_comp, e₁, e₂, _root_.mul_assoc]
    intro Z r z J hJ
    exact (congrArg (gs r z _) (E _)).trans (hσ' Z r z J hJ)
  · refine inj _ ((fn_ext fun y hy => ?_).trans (map_zero _).symm)
    choose I hI using fun χ : (DegPre.BF D.toPre F).left ⟶ D.toPre.P.A.left => exists_chart D.toPre.P.isLB (χ y)
    have hy' : (𝟙 _ ≫ (DegPre.prB D.toPre F).left) y ∈ LB.wchart D.toPre.P.L (D.toPre.famφB β) j := hy
    have e : sval (s''.s β) (𝟙 _) y I = 0 :=
      (congrArg (gs _ y _) (hP.2 β hβ _)).trans (gs_zero _ y _ (Good.mem hI _ _))
    have e' := sval_of_secScal (hf'' β) (𝟙 _) y hI
    rw [e, mul_zero] at e'
    refine (gs_pull (𝟙 _) _ y _ hy _).trans ((sec_trans (f'' β) _ y hy' (Good.mem hI _ _)).trans ?_)
    exact (congrArg _ e').trans ((mul_zero _).trans (gs_zero _ y _ hy).symm)
end GlobalTheory.PullIntegral
