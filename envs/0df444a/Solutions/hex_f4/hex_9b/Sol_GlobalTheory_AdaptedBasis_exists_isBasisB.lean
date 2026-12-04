-- Prove2me | solution 1 for GlobalTheory.AdaptedBasis.exists_isBasisB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:59:40.105298+00:00
-- url     : https://prove2.me/submissions/78a68ad0-e06b-422a-9085-437ba93bcd49

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_9e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFamilyOfStrictMin
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_5f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyLinearEquivOfRel
import Definitions.hex_a6.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestQuadraticFormEqPsiValuationMulStatement
import Definitions.hex_5e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedTestDimensionsAndSplitFibreStatement
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_9f.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdNeg
import Definitions.hex_ee.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisSectionsModK
import Theorems.hex_22.hex_07.Thm_GlobalTheory_AdaptedBasis_exists_basis_of_iso
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0b.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_comp_cQ
import Theorems.hex_af.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_prod_famB
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.AdaptedBasis
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamDimension IsLocalRing
namespace GlobalTheory.AdaptedBasis
theorem _root_.solution (hT : SecTwistSt) {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] (D : DegPre R)
    {k : ℕ} (hk : 1 ≤ k) (α : D.X) : ∃ b : Fin (k ^ D.P.g) → D.SecB k α, IsBasisB D b := by
  let T : Over (Spec (CommRingCat.of R)) := Over.mk (𝟙 _)
  obtain ⟨⟨b, hb⟩, -⟩ := hT _ D.P k hk R (𝟙 _) (SectionScalarValuation.cQ D T α)
  let a : D.P.A ⟶ T := Over.homMk D.P.A.hom (Category.comp_id _)
  have ha : ∀ {Z : Over (Spec (CommRingCat.of R))} (x y : Z ⟶ T), x = y := fun x y =>
    Over.OverMorphism.ext (((Category.comp_id _).symm.trans (Over.w x)).trans
      ((Category.comp_id _).symm.trans (Over.w y)).symm)
  let h : D.P.A ⟶ T ⊗ D.P.A := lift a (𝟙 _)
  have e₁ : h ≫ snd T D.P.A = 𝟙 _ := lift_snd _ _
  have e₂ : snd T D.P.A ≫ h = 𝟙 _ := CartesianMonoidalCategory.hom_ext _ _ (ha _ _)
    (by rw [Category.assoc, e₁, Category.comp_id, Category.id_comp])
  obtain ⟨e, he⟩ := exists_gen_of_local (V := R) D.P.L D.P.isLB (K := Fin 2)
    ![(SectionScalarValuation.cQ D T α).left, (1 : T ⟶ D.P.A).left] ![-1, 1]
  have e₃ : (snd T D.P.A).left ≫ D.P.A.hom = (fst T D.P.A).left :=
    congrArg (fun q => q.left) (ha (snd T D.P.A ≫ a) (fst T D.P.A))
  obtain ⟨b', hb'⟩ := exists_basis_of_iso D.P.isLB h.left (snd T D.P.A).left (congrArg (fun q => q.left) e₁)
    (congrArg (fun q => q.left) e₂) (φ' := D.famφB α) (ε' := DegPre.famε k)
    (LB.pullGen D.P.L _ _ e a.left) (pullGen_isGen _ _ _ _ he _) (fun U _ w => by
      have p := SectionScalarValuation.prod_famB D (𝟙 _) α k w
      simp only [Over.id_left, Category.id_comp] at p
      rw [p]
      have a₀ : h.left ≫ (snd T D.P.A).left = 𝟙 _ := congrArg (fun q => q.left) e₁
      have a₁ : a.left ≫ (SectionScalarValuation.cQ D T α).left = (SectionScalarValuation.cQ D D.P.A α).left := congrArg (fun x => x.left) (SectionScalarValuation.comp_cQ D a α)
      have a₂ : a.left ≫ (1 : T ⟶ D.P.A).left = (1 : D.P.A ⟶ D.P.A).left :=
        congrArg (fun x : D.P.A ⟶ D.P.A => x.left) (MonObj.comp_one (M := D.P.A) a)
      have a₃ : h.left ≫ (translPt D.P.A (SectionScalarValuation.cQ D T α)).left = (𝟙 D.P.A * SectionScalarValuation.cQ D D.P.A α).left := by
        have : h ≫ translPt D.P.A (SectionScalarValuation.cQ D T α) = 𝟙 D.P.A * SectionScalarValuation.cQ D D.P.A α := by
          show h ≫ ((fst T D.P.A ≫ SectionScalarValuation.cQ D T α) * snd T D.P.A) = _
          rw [MonObj.comp_mul, e₁, ← Category.assoc, SectionScalarValuation.comp_cQ, mul_comm]
        exact congrArg (fun x => x.left) this
      rw [Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two, ← _root_.mul_assoc]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (fun x => w x ^ ((k : ℤ) - 1)) a₀) ?_)
        ?_) ?_
      · exact (zpow_one _).trans (congrArg w a₃)
      · exact (zpow_neg_one _).trans (congrArg (fun x => (w x)⁻¹) a₁)
      · exact (zpow_one _).trans (congrArg w a₂)) (scal D.P.A.hom) b (fun s => by
      refine (Equiv.existsUnique_congr (Equiv.piCongrRight fun _ : Fin (k ^ D.P.g) =>
        (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv.toEquiv) fun c => ?_).2 (hb s)
      have : ∀ x : R, (snd T D.P.A).left.appTop.hom (scal D.P.A.hom x) = (fst T D.P.A).left.appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom x) := fun x => by
        rw [← e₃]; rfl
      simp only [this]
      rfl)
  exact ⟨b', hb'⟩
end GlobalTheory.AdaptedBasis
