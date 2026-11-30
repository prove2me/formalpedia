-- Prove2me | solution 1 for GlobalTheory.Ex.UnifModel.exists_cart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:47:28.283789+00:00
-- url     : https://prove2.me/submissions/1f91bc88-ae29-4026-8c83-d2e143636f5c

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_9f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteTorusExtensionOfModel
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtIsGtOfTorusExtension
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_89.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RangeSubsetAbLocusOfIsProper
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_94.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFinsetFactor
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPoints
import Theorems.hex_87.hex_c1.Thm_GlobalTheory_Ex_UnifModel_iso_pull
import Theorems.hex_d1.hex_de.Thm_GlobalTheory_Ex_UnifModel_iso_comp
import Theorems.hex_ef.hex_94.Thm_GlobalTheory_Ex_UnifModel_iso_of_map
import Theorems.hex_84.hex_50.Thm_GlobalTheory_Ex_UnifModel_exists_cancel
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_79.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cancel
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnifModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)
namespace GlobalTheory.Ex.UnifModel
theorem _root_.solution {V : Type} [CommRing V] [IsDomain V] {C : Type} [Field C] [Algebra (FractionRing V) C] {I : Ideal V}
    (χ : Sp V ⟶ Y.X) (t : SAB H (Sp V)) (mp : SABMap t Y.t χ) (P : PELUnif I t) (y : Sp C ⟶ Xo.XF c)
    (h : jFK (R := V) C ≫ jK V ≫ χ = y ≫ Y.j) (o : Full D C) (ho : FullAt Y y o) :
    ∃ φ : o.P.A.left ⟶ P.A.A.left, IsGrpPullback o.P.A P.A.A (jFK (R := V) C) φ ∧ LBIso o.P.L (P.A.L.pull φ) ∧
      letI := H.starRing; ∀ x, (o.oa.act x).left ≫ φ = φ ≫ (P.oA.act x).left := by
  let := H.starRing
  obtain ⟨φ₀, h₀, e₀, a₀, -⟩ := ho
  have := P.U.gen_hom
  have hi : P.U.gen.inv.left ≫ P.U.gen.hom.left = 𝟙 _ := by rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left]
  have : IsMonHom P.U.gen.symm.hom := inferInstanceAs (IsMonHom P.U.gen.inv)
  have hb : IsGrpPullback P.A.A Y.t.G (jK V ≫ χ) (P.U.gen.inv.left ≫ pullback.fst t.G.hom (jK V) ≫ mp.cm.F) :=
    ((isGrpPullback_of_iso P.U.gen.symm).comp ((isGrpPullback_pullback t.G (jK V)).comp mp.cart)).congr
      (Category.id_comp _) rfl
  have hN := pull_isLB t.PP.isLB (pullback.fst t.G.hom (jK V))
  have e₁ : LBIso (P.A.L.pull P.U.gen.hom.left) (t.PP.L.pull (pullback.fst t.G.hom (jK V))) := P.bundle ▸ P.U.ext
  have e₂ : LBIso P.A.L ((t.PP.L.pull (pullback.fst t.G.hom (jK V))).pull P.U.gen.inv.left) :=
    LBIso.chartPull (Geo.Tor.chartPullId _) (chartPullUnpull _ _ hi)
      (iso_pull e₁.symm P.U.gen.inv.left rfl) |>.symm
  obtain ⟨φ, hφ, eφ, aφ⟩ := exists_cancel (g := jFK (R := V) C) ((h₀.comp Y.m.cart).congr h.symm rfl) hb
    Y.t.PP.isLB P.A.isLB o.P.isLB (iso_comp o.P.isLB Y.oF.t.PP.isLB Y.t.PP.isLB e₀ (iso_of_map Y.m))
    (iso_comp P.A.isLB hN Y.t.PP.isLB e₂ (iso_pull (iso_of_map mp) _ rfl))
  refine ⟨φ, hφ, eφ, fun x => aφ _ _ (Y.t.act.act x).left ?_ ?_⟩
  · rw [← Category.assoc, a₀, Category.assoc, Y.m.act, Category.assoc]
  · have k₁ : P.oA.act x ≫ P.U.gen.inv = P.U.gen.inv ≫ (Over.pullback (jK V)).map (t.act.act x) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact ((Iso.inv_comp_eq _).2 (P.lin.ext x)).symm
    have k₂ : ((Over.pullback (jK V)).map (t.act.act x)).left ≫ pullback.fst t.G.hom (jK V) =
        pullback.fst t.G.hom (jK V) ≫ (t.act.act x).left := pullback.lift_fst _ _ _
    rw [← Category.assoc, ← Over.comp_left, k₁, Over.comp_left, Category.assoc, Category.assoc, Category.assoc,
      ← mp.act]
    exact congrArg _ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) k₂).trans (Category.assoc _ _ _)))
end GlobalTheory.Ex.UnifModel
