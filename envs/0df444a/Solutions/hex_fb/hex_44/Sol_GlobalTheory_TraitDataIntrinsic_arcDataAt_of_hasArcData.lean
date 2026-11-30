-- Prove2me | solution 1 for GlobalTheory.TraitDataIntrinsic.arcDataAt_of_hasArcData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:35:50.29763+00:00
-- url     : https://prove2.me/submissions/71c5e79d-c843-4ebf-a6f2-cd6be5a1a098

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_73.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_LocalFramePowerSections
import Definitions.hex_4f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValuationExtension
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_96.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DataAtTraitsOfTraitData
import Theorems.hex_54.hex_5f.Thm_GlobalTheory_TraitDataIntrinsic_exists_generic
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TraitDataIntrinsic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)
namespace GlobalTheory.TraitDataIntrinsic
theorem _root_.solution {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'} (a : ArcIn D l β O' b) {W : Type}
    [CommRing W] [IsDomain W] [IsLocalRing W] (f : O' →+* W) (u : W) {χ : Sp W ⟶ Y.X} {v : Sp (FractionRing W) ⟶ Xo.XF c}
    (hv : v ≫ Y.j = Out.jK W ≫ χ) (h : Y.HasArcData a (IsLocalRing.maximalIdeal W) f u χ) :
    GlobalTheory.IndefiniteRowSideFullHecke.LocalFramePowerSections.ArcDataAt Xo a f u (v ≫ pullback.fst _ _) := by
  obtain ⟨t, m, P, φ, he, w, e, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨t', m₁, n, m₂, e₁, e₂⟩ := exists_generic Y m hv
  refine ⟨t, t', m₁, m₂, P, φ, he, w, e, h1, h2, h3, h4, h5, fun F _ _ _ _ uF hf hu => ?_⟩
  obtain ⟨k₁, k₂⟩ := h6 F uF hf hu
  refine ⟨k₁, fun k p₀ σ hσ q₀ q x x' hq hy hz hx₁ hx₂ => ?_⟩
  have : IsPreimmersion (Out.jK W) :=
    IsPreimmersion.of_isLocalization (R := W) (S := FractionRing W) (nonZeroDivisors W)
  have hb : x' ≫ t'.G.hom = Out.jFK (R := W) F := by
    rw [← cancel_mono (Out.jK W), Category.assoc, ← m₁.cart.1.w, ← Category.assoc]
    refine (congrArg (· ≫ t.G.hom) hx₁).trans ?_
    have w₁ : P.U.gen.inv.left ≫ pullback.snd t.G.hom (Out.jK W) = P.A.A.hom := Over.w P.U.gen.inv
    have w₂ : x.left ≫ P.A.A.hom = Out.jFK (R := W) F := Over.w x
    simp only [Category.assoc]
    rw [pullback.condition, ← w₂, ← w₁]
    simp only [Category.assoc]
  have key : ∀ σ' : 𝟙_ (Over (Xo.XF c)) ⟶ Y.oF.t.G, σ'.left ≫ Y.m0.toSABMap.φ = pullback.fst _ _ ≫ σ.left →
      x.left ≫ P.U.gen.inv.left ≫ pullback.fst t.G.hom (Out.jK W) ≫ m.φ =
        (Out.jFK (R := W) F ≫ v) ≫ σ'.left ≫ Y.m.φ := fun σ' hσ' => by
    have w₃ : σ'.left ≫ Y.oF.t.G.hom = 𝟙 _ := Over.w σ'
    have hn : x' ≫ n.φ = (Out.jFK (R := W) F ≫ v) ≫ σ'.left := by
      apply Y.m0.cart.1.hom_ext
      · refine (Category.assoc _ _ _).trans ((congrArg (x' ≫ ·) e₂.symm).trans (hx₂.trans ?_))
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hσ')).symm
        simp only [Category.assoc]
      · refine (Category.assoc _ _ _).trans ((congrArg (x' ≫ ·) n.cart.1.w).trans ?_)
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) w₃).trans (Category.comp_id _))).symm
        rw [← Category.assoc, hb]
    refine Eq.trans ?_ ((congrArg (· ≫ Y.m.φ) hn).trans (Category.assoc _ _ _))
    rw [Category.assoc, ← e₁, ← Category.assoc x', hx₁]
    simp only [Category.assoc]
  have hyF : (Out.jFK (R := W) F ≫ v) ≫ Y.j = Out.jFK (R := W) F ≫ Out.jK W ≫ χ := by
    rw [Category.assoc, hv]
  rcases hσ with ⟨hk, z, hp, rfl⟩ | ⟨hk, z, hz', hp, rfl⟩
  · exact k₂ _ hyF k p₀ _ (.inl ⟨hk, z, hp, rfl⟩) q₀ q x hq hy hz (key _ (Y.m0.etaA z))
  · exact k₂ _ hyF k p₀ _ (.inr ⟨hk, z, hz', hp, rfl⟩) q₀ q x hq hy hz (key _ (Y.m0.eta z))
end GlobalTheory.TraitDataIntrinsic
