-- Prove2me | solution 1 for GlobalTheory.OddLinearisation.exists_cocycle_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:08:12.796738+00:00
-- url     : https://prove2.me/submissions/88d9e5d8-a4a1-45e2-8adc-6e9026cc2829

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_bd.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbPowDescendsOfIsotropic
import Definitions.hex_30.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SeesawRigidifiedLineBundleDenseFibresStatement
import Definitions.hex_c1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymAndLinearisationOdd
import Theorems.hex_9d.hex_13.Thm_GlobalTheory_OddLinearisation_sq_lift_mul
import Theorems.hex_3d.hex_da.Thm_GlobalTheory_OddLinearisation_comp_transl
import Theorems.hex_a8.hex_47.Thm_GlobalTheory_OddLinearisation_comp_neg
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_CommutatorPairing_exists_ratio
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c5.hex_bc.Thm_GlobalTheory_SymLiftOdd_exists_const
import Theorems.hex_64.hex_0e.Thm_GlobalTheory_SymLiftOdd_exists_ratio
import Theorems.hex_8d.hex_97.Thm_GlobalTheory_ThetaSplit_transl_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.OddLinearisation
open KerPow ThetaSplit
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {M : LB A.left}
namespace GlobalTheory.OddLinearisation
theorem _root_.solution (hG : Out.GlobalFnsSt) (hA : IsAbelianScheme A) (hM : M.IsLB) {C : Type} [CommGroup C]
    (i d : C →* (𝟙_ (Over S) ⟶ A)) (hd : ∀ c, d c * d c = i c)
    (ν : LB.Gen (LB.LinComb M (K := Fin 2) ![𝟙 _, ((𝟙 A)⁻¹).left] ![1, -1])) (hν : ν.IsGen)
    (f : ∀ c, LB.Gen (LB.LinComb M (K := Fin 2) ![𝟙 _, transl (d c)] ![1, -1])) (hf : ∀ c, (f c).IsGen)
    (comm : ∀ c c' (r : A.left ⟶ A.left) (y : A.left) (J), Good M y J →
      val (f c) r y J * val (f c') (r ≫ transl (d c)) y J = val (f c') r y J * val (f c) (r ≫ transl (d c')) y J) :
    ∃ u : ∀ c, LB.Gen (LB.LinComb M (K := Fin 2) ![𝟙 A.left, transl (i c)] ![1, -1]),
      (∀ c, (u c).IsGen) ∧ ∀ c c', LB.Gen.Corr M _ _ _ _ (u (c * c'))
        (LB.mulGen M _ _ _ _ (u c) (LB.pullGen M _ _ (u c') (transl (i c)))) := by
  have hp := (hG S A hA).2
  have he : η[A].left ≫ A.hom = 𝟙 _ := Over.w _
  have nn : ((𝟙 A)⁻¹).left ≫ ((𝟙 A)⁻¹).left = 𝟙 A.left := by rw [comp_neg, inv_inv]; rfl
  have hδ : ∀ c, ∃ δ : LB.Gen (LB.LinComb M (K := Fin 2) ![𝟙 _, transl (d c)] ![-1, 1]), δ.IsGen ∧
      ∀ (g : A ⟶ A) (y : A.left) (J), Good M y J → val δ g.left y J =
        val (f c) (((toUnit A ≫ d c) * g)⁻¹).left y J * val ν ((toUnit A ≫ d c) * g).left y J *
          (val ν g.left y J)⁻¹ := fun c => by
    have e : (transl (d c) ≫ ((𝟙 A)⁻¹).left) ≫ transl (d c) = ((𝟙 A)⁻¹).left := by
      rw [comp_neg, comp_transl, mul_inv, mul_inv_cancel_left]
    obtain ⟨δ, h₁, h₂⟩ := exists_gen hM (K' := Fin 2) (φ' := ![𝟙 _, transl (d c)]) (ε' := ![-1, 1]) (fun U _ h => by
        simp only [Fintype.prod_sum_type, Fin.prod_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
          Matrix.cons_val_one, Category.comp_id, e]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_zpow]
        module)
      (LB.mulGen M _ _ _ _ (LB.mulGen M _ _ _ _ (LB.pullGen M _ _ (f c) (transl (d c) ≫ ((𝟙 A)⁻¹).left))
        (LB.pullGen M _ _ ν (transl (d c)))) (LB.invGen M _ _ ν))
      (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.pullGen_isGen _ _ _ _ (hf c) _)
        (DVR.pullGen_isGen _ _ _ _ hν _)) (DVR.invGen_isGen _ _ _ _ hν))
    refine ⟨δ, h₁, fun g y J hJ => ?_⟩
    rw [h₂ _ _ y J hJ, val_mul hJ, val_mul hJ, val_inv, val_pull hJ, val_pull hJ, ← Category.assoc, comp_transl,
      comp_neg]
  choose δ hδ vδ using hδ
  have hu : ∀ c, ∃ u : LB.Gen (LB.LinComb M (K := Fin 2) ![𝟙 _, transl (i c)] ![1, -1]), u.IsGen ∧
      ∀ (g : A ⟶ A) (y : A.left) (J), Good M y J → val u g.left y J =
        val (f c) g.left y J * (val (δ c) ((toUnit A ≫ d c) * g).left y J)⁻¹ := fun c => by
    obtain ⟨u, h₁, h₂⟩ := exists_gen hM (K' := Fin 2) (φ' := ![𝟙 _, transl (i c)]) (ε' := ![1, -1]) (fun U _ h => by
        simp only [Fintype.prod_sum_type, Fin.prod_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
          Matrix.cons_val_one, Category.comp_id, ← transl_mul, hd]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_zpow]
        module)
      (LB.mulGen M _ _ _ _ (f c) (LB.invGen M _ _ (LB.pullGen M _ _ (δ c) (transl (d c)))))
      (DVR.mulGen_isGen _ _ _ _ _ _ _ (hf c) (DVR.invGen_isGen _ _ _ _ (DVR.pullGen_isGen _ _ _ _ (hδ c) _)))
    refine ⟨u, h₁, fun g y J hJ => ?_⟩
    rw [h₂ _ _ y J hJ, val_mul hJ, val_inv, val_pull hJ, comp_transl]
  choose u hu vu using hu
  have hc : ∀ c, ∃ b : Γ(S, ⊤)ˣ, ∀ (g : A ⟶ A) (y : A.left) (J), Good M y J →
      val (f c) g.left y J * val (δ c) g.left y J = gm A.hom y ⊤ b := fun c => by
    obtain ⟨b, hb⟩ := SymLiftOdd.exists_const hM A.hom η[A].left he hp (fun U _ h => by
        simp only [Fintype.prod_sum_type, Fin.prod_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_zpow, ofMul_one]
        module) (DVR.mulGen_isGen _ _ _ _ _ _ _ (hf c) (hδ c))
    exact ⟨b, fun g y J hJ => by rw [← val_mul hJ, hb _ _ y J hJ, Over.w]⟩
  choose b hb using hc
  refine ⟨u, hu, fun c c' => ?_⟩
  obtain ⟨a, ha⟩ := CommutatorPairing.exists_ratio hM (fun U _ h => by
      simp only [Fintype.prod_sum_type, Fin.prod_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Category.comp_id, ← transl_mul, map_mul]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow]
      module) A.hom η[A].left he hp (hf (c * c'))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (hf c) (DVR.pullGen_isGen _ _ _ _ (hf c') (transl (d c))))
  refine corr_of_val hM fun y J hJ => ?_
  have key := sq_lift_mul (fun g : A ⟶ A => val (f c) g.left y J) (fun g => val (f c') g.left y J)
    (fun g => val (f (c * c')) g.left y J) (fun g => val ν g.left y J) (toUnit A ≫ d c) (toUnit A ≫ d c')
    (gm A.hom y ⊤ a) (gm A.hom y ⊤ (b c)) (gm A.hom y ⊤ (b c'))
    (fun g => by rw [ha _ _ y J hJ, val_mul hJ, val_pull hJ, comp_transl, Over.w])
    (fun g => by rw [← vδ c g y J hJ, hb c g y J hJ]) (fun g => by rw [← vδ c' g y J hJ, hb c' g y J hJ])
    (fun g => by rw [← comp_transl, ← comp_transl, comm c c' _ y J hJ]) (𝟙 A)
  have e₁ : toUnit A ≫ d (c * c') = (toUnit A ≫ d c) * (toUnit A ≫ d c') := by rw [map_mul, MonObj.comp_mul]
  have e₂ : toUnit A ≫ i c = (toUnit A ≫ d c) * (toUnit A ≫ d c) := by rw [← hd, MonObj.comp_mul]
  rw [val_mul hJ, val_pull hJ]
  show val (u (c * c')) (𝟙 A : A ⟶ A).left y J =
    val (u c) (𝟙 A : A ⟶ A).left y J * val (u c') ((𝟙 A : A ⟶ A).left ≫ transl (i c)) y J
  rw [comp_transl, vu _ _ y J hJ, vu _ _ y J hJ, vu _ _ y J hJ,
    vδ _ _ y J hJ, vδ _ _ y J hJ, vδ _ _ y J hJ, e₁, e₂]
  exact key
end GlobalTheory.OddLinearisation
