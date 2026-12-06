-- Prove2me | solution 1 for GlobalTheory.OneOrder.psJet_of_box
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:31:36.709545+00:00
-- url     : https://prove2.me/submissions/c1c3e561-7b24-48d7-a17f-21e6ed11a56a

import Mathlib
import Definitions.hex_4b.hex_95.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GCorCut
import Definitions.hex_76.hex_c8.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_HarmInvA
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_39.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlphaFormHarmonicValueAtFramedPoint
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicValueConnectionIntegralChart
import Definitions.hex_58.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TranslateThetaFrameGermEqUnitMulBoxProduct
import Definitions.hex_7a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OneColumnTranslateSectionRootOfUnityMul
import Definitions.hex_a7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaRuleValueIntegralFramedPointExtensionField
import Definitions.hex_72.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JetDUnique
import Definitions.hex_fd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetFramesDifferByUnitEachOrder
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_cf.hex_65.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndTop
import Definitions.hex_28.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicValueTranslateAny
import Theorems.hex_2d.hex_ed.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_JetTr_jetCoef_alg
import Theorems.hex_d8.hex_1f.Thm_GlobalTheory_BoxFamily_exists_boxPull_gen
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_8f.hex_1e.Thm_GlobalTheory_BoxSectionValues_main
import Theorems.hex_f5.hex_8e.Thm_GlobalTheory_GroupExpansionLinear_expandsG_sum
import Theorems.hex_02.hex_a0.Thm_GlobalTheory_OneOrder_jetAt_smul
import Theorems.hex_de.hex_bc.Thm_GlobalTheory_PowGerm_BoxGerm_gs_spMap
import Theorems.hex_cf.hex_e4.Thm_GlobalTheory_PowGerm_BoxGerm_sval_along
import Theorems.hex_98.hex_57.Thm_GlobalTheory_PowGerm_FrameN_coef_cpy
import Theorems.hex_a6.hex_00.Thm_GlobalTheory_PowGerm_FrameN_core_iff
import Theorems.hex_d3.hex_6c.Thm_GlobalTheory_PowGerm_FrameN_corr_genCast
import Theorems.hex_01.hex_73.Thm_GlobalTheory_PowGerm_FrameN_pow_ext
import Theorems.hex_68.hex_2b.Thm_GlobalTheory_PowGerm_FrameN_val_along
import Theorems.hex_70.hex_5b.Thm_GlobalTheory_PowGerm_FrameN_val_cast_prod
import Theorems.hex_49.hex_d7.Thm_GlobalTheory_PowGerm_FrameN_zV_pr
import Theorems.hex_6b.hex_ef.Thm_GlobalTheory_expandsG_bijective_of_dvr
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_68.hex_59.Thm_GlobalTheory_twistBaseChange_and_valuation_statements
import Theorems.hex_05.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_prod
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.OneOrder
open GlobalTheory.BoxFamily FrameN BoxGerm
set_option maxHeartbeats 1000000
theorem solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {V : Type} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] {t : SAB H (Sp V)} (P : PELUnif (maximalIdeal V) t)
    {d : ℕ} (act : 𝓞 E → Fin d → PS V 1 d) (xT : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G)
    (eT : ∀ m, FrTyG t (𝟙 (Sp V)) d xT m) (wPT : PrimTyG t)
    (τ₁ : Frames P.U.LG.L (κ := Fin 1 × Fin d) xT) (g₁ : τ₁.Gen) (el : IsEL P xT act eT wPT τ₁)
    (n : ℕ) (D' : DegData V (maximalIdeal V)) (A' : PolAV (Spec (CommRingCat.of (FractionRing V)))) (G' : Over (Sp V))
    [GrpObj G'] [IsCommMonObj G'] (pD : IsPowDeg D'.toPre P.D.toPre n) (pA : IsPowPolAV A' P.A n) (pG : IsPowGrp G' t.G n)
    (U' : Unif (maximalIdeal V) D' A' G') (PU : UnifPowOf3 pD pA pG U' P.U)
    (F : Type) [Field F] [Algebra (FractionRing V) F] [Algebra V F] [IsScalarTower V (FractionRing V) F] (q : ℕ)
    (hq : 1 ≤ q) (m : ℕ) (σ : Fin n → P.U.toUnifPre.SecGF F q) (s : Fin n → Fam P.D.toPre F q)
    (a : Fin n → Jet F (Fin 1 × Fin d) m) (σ' : U'.toUnifPre.SecGF F q) (S : Fam D'.toPre F q) (c : F) (h : PS F n d)
    (hσ : ∀ i, P.U.toUnifPre.ExpandsG F q (σ i) (s i))
    (ha : ∀ i, JetAt P.U.toUnifPre m (xT m) (τ₁ m) F q (σ i) (a i))
    (hS : IsBoxFam pD F q S s) (hE' : U'.toUnifPre.ExpandsG F q σ' (c • S))
    (hh : IsGermN P xT act eT wPT pG PU.toUnifPowOf F q σ' h) :
    psJet m h = algebraMap F _ c * ∏ i, jetCopy (S := F) d m i (a i) := by
  obtain ⟨h₁, h₂, -, h₄, -⟩ := GlobalTheory.firstFiveLaws
  have hT := GlobalTheory.twistBaseChange_and_valuation_statements.1
  have hM : P.U.LG.L.IsLB := P.U.LG.isLB
  have hM' : U'.LG.L.IsLB := U'.LG.isLB
  obtain ⟨τ, hτ, hv₀⟩ := exists_boxPull_gen (pr := fun i => (pG.pr i).left) PU.wL PU.wL_gen hM hM' (K := Fin 1)
      (φ' := fun _ => (zV pG xT m).left) (φ := fun _ _ => (xT m).left) (ε := fun _ => 1) (cpy V n d m)
      (fun i _ => zV_pr pG xT m i) (fun _ => τ₁ m) (fun _ => g₁ m)
  have hv : ∀ (Z : Scheme.{0}) (r : Z ⟶ Sp (Jet V (Fin n × Fin d) m)) (y : Z) (J J'), Good P.U.LG.L y J →
      Good U'.LG.L y J' →
      om PU.wL y J J' (r ≫ (zV pG xT m).left) * val τ r y J' = ∏ i, val (τ₁ m) (r ≫ cpy V n d m i) y J := by
    intro Z r y J J' hJ hJ'
    have := hv₀ Z r y J J' hJ hJ'
    rwa [Fin.prod_univ_one, zpow_one] at this
  obtain ⟨z, a', b', h₀, hp, k₂, k₃, k₄⟩ := hh m
  have hzg : z ≫ UnifPre.gFK (R := V) (G := G') F =
      spMap (jetCoef (algebraMap V F) (Fin n × Fin d) m) ≫ (zV pG xT m).left := by
    refine pow_ext pG _ _ ?_ fun i => ?_
    · have hg : UnifPre.gFK (R := V) (G := G') F ≫ G'.hom =
          (CartesianMonoidalCategory.fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G')).left ≫
            (TFK (R := V) F).hom ≫ jK V := by
        rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc, Over.w]
        exact congrArg (· ≫ jK V) (Over.w (snd (TFK (R := V) F) ((Over.pullback (jK V)).obj G')))
      rw [Category.assoc, hg, ← Category.assoc, h₀, Category.assoc _ (zV pG xT m).left, Over.w (zV pG xT m)]
      show spMap _ ≫ spMap (algebraMap (FractionRing V) F) ≫ spMap (algebraMap V (FractionRing V)) =
        spMap _ ≫ spMap (algebraMap V (Jet V (Fin n × Fin d) m)) ≫ 𝟙 _
      simp only [spMap, Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [JetTr.jetCoef_alg, ← IsScalarTower.algebraMap_eq]
    · rw [Category.assoc, hp, Category.assoc, zV_pr, ← Category.assoc, coef_cpy, jptN]
  obtain ⟨σb, hσb, -⟩ := (GlobalTheory.expandsG_bijective_of_dvr h₁ h₂ h₄ hT V D' A' G' U' F q hq).2 S
  obtain ⟨σc, -, hu⟩ := (GlobalTheory.expandsG_bijective_of_dvr h₁ h₂ h₄ hT V D' A' G' U' F q hq).2 (c • S)
  have hsc := GlobalTheory.GroupExpansionLinear.expandsG_sum V D' A' G' U' F q 1 (fun _ => c) (fun _ => σb) (fun _ => S)
    (GlobalTheory.ExpansionLinear.secComb (fun _ : Fin 1 => scal (fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G')).left c)
      (fun _ => σb)) (fun _ => hσb) (fun _ => rfl)
  rw [Fin.sum_univ_one] at hsc
  have hσ' := (hu _ hE').trans (hu _ hsc).symm
  choose zi hz₀ hz₁ hz₂ using ha
  have hc : ∀ i, cpy F n d m i ≫ spMap (jetCoef (algebraMap V F) (Fin 1 × Fin d) m) = jcN V F d n m i := fun i => by
    rw [jcN]
    simp only [spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have main := GlobalTheory.BoxSectionValues.main h₁ h₂ h₄ hT V n P.D D' P.A A' t.G G' pD pA pG U' P.U PU F q hq σ s σb S
    hσ hS hσb _ z (fun i => cpy F n d m i ≫ zi i)
    (fun i => by rw [hp, Category.assoc, hz₁, ← Category.assoc, hc, jptN])
    (fun i => by
      rw [h₀, Category.assoc, hz₀]
      simp only [spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [AlgHom.comp_algebraMap])
  have core := (core_iff (pr := fun i => (pG.pr i).left) hM hM' PU.wL PU.wL_gen (τ₁ m) (g₁ m) (cpy V n d m)
      (zV_pr pG xT m) τ hτ hv (spMap (jetCoef (algebraMap V F) (Fin n × Fin d) m))
      (UnifPre.gFK (R := V) (G := G') F) z hzg q
      (genCast (congrArg RigLB.L P.bundle).symm _ _ (GeneratorPullback.finProdGen t.PP.L (J := Fin n) _ _ fun i =>
        LB.pullGen t.PP.L _ _ (genPowG t _ _ (eLG t (𝟙 (Sp V)) d xT act eT wPT m) q) (jcN V F d n m i)))
      (fun y J hJ => (val_cast_prod t _ _ _ _ _ q _ y J hJ).trans (Finset.prod_congr rfl fun i _ => by
        rw [coef_cpy]
        have := val_along hM _ _ _ _ (el m) (jcN V F d n m i) y J hJ
        rw [Category.comp_id] at this
        exact congrArg (· ^ q) this.symm)) σ' (toΓ _ (psJet m h))).1 ⟨a', b', k₂, (corr_genCast _ _ _).1 k₃, k₄⟩
  refine jetAt_smul U'.toUnifPre F m (zV pG xT m) τ q σb σ' c _ _ (fun jj => ?_) ⟨z, h₀, hzg, fun y J' hJ' => ?_⟩
    ⟨z, h₀, hzg, core⟩
  · have e : σ'.f jj = ∑ _i : Fin 1, resTop _ (scal (fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G')).left c) *
        σb.f jj := by rw [hσ']; rfl
    rwa [Fin.sum_univ_one] at e
  · obtain ⟨J, hJ⟩ := exists_good_at hM y
    have e₁ : (om PU.wL y J J' (z ≫ UnifPre.gFK (R := V) (G := G') F) ^ q).val * sval σb z y J' =
        ∏ i, sval (σ i) (cpy F n d m i ≫ zi i) y J := main y J J' hJ hJ'
    have e₂ : ∀ i, sval (σ i) (cpy F n d m i ≫ zi i) y J =
        gs (𝟙 _) y ⊤ (toΓ _ (jetCopy (S := F) d m i (a i))) *
          (val (τ₁ m) (spMap (jetCoef (algebraMap V F) (Fin n × Fin d) m) ≫ cpy V n d m i) y J ^ q).val := fun i => by
      rw [sval_along hM _ (zi i) _ _ (hz₁ i) q (σ i) (τ₁ m) _ (hz₂ i) (cpy F n d m i) y J hJ, hc, coef_cpy, gs_spMap]
      rfl
    have e₃ := hv _ (spMap (jetCoef (algebraMap V F) (Fin n × Fin d) m)) y J J' hJ hJ'
    rw [← hzg] at e₃
    rw [Finset.prod_congr rfl fun i _ => e₂ i, Finset.prod_mul_distrib, ← Units.coe_prod, Finset.prod_pow, ← e₃,
      mul_pow, Units.val_mul, mul_left_comm, ← gs_prod _ y ⊤ trivial, ← map_prod] at e₁
    exact (Units.mul_right_inj _).1 e₁
