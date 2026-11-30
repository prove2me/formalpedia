-- Prove2me | solution 1 for GlobalTheory.IntegralGt.exists_gtPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:49:52.059194+00:00
-- url     : https://prove2.me/submissions/8730477c-5590-4e76-8a17-523a22f9e0bd

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitLevels
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_cb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestFieldFiniteOverPadicStatement
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusExtensionPointOfIntegralModelPoint
import Theorems.hex_95.hex_39.Thm_GlobalTheory_FormalPoint_exists_factor_level
import Theorems.hex_3a.hex_6b.Thm_GlobalTheory_FormalPoint_reduction_fstG
import Theorems.hex_fa.hex_42.Thm_GlobalTheory_FormalPoint_reduction_hom
import Theorems.hex_27.hex_7e.Thm_GlobalTheory_RedTotal_corr_of_levels
import Theorems.hex_cb.hex_21.Thm_GlobalTheory_RedTotal_exists_gen_levels
import Theorems.hex_be.hex_01.Thm_GlobalTheory_RedTotal_formEq_mult
import Theorems.hex_12.hex_34.Thm_GlobalTheory_RedTotal_reduction_succ
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_existsUnique_over_of_isAdicFamily
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5f.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cPoint_zero
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.IntegralGt
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] (U : UnifPre I D A G) {S : Type} [CommRing S] {φ : R →+* S} [IsLocalRing S]
open FormalPoint RedTotal
namespace GlobalTheory.IntegralGt
theorem _root_.solution [IsAdicComplete (I.map φ) S] (x : Over.mk (spMap φ) ⟶ G) :
    ∃ g : GtPt D.toPre (Over.mk (spMap φ)), ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ Sp S)
      (y : Z ⟶ (thickObj R I e G).left), y ≫ (fstG I e G).left = r ≫ x.left →
      y ≫ (U.gt e).pG.left = r ≫ g.b.left ∧ ∀ χ z C, Good D.toPre.P.L z C →
        val ((U.gt e).t χ) y z C = val (g.s χ) r z C := by
  have hL := D.toPre.P.isLB
  have hf : IsAdicFamily (I.map φ) fun e => reduction I x e ≫ (U.gt e).pG.left := fun e => by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [reduction_succ, Category.assoc, U.gt_q]
  obtain ⟨b₀, ⟨hb₁, hb₂⟩, -⟩ := existsUnique_over_of_isAdicFamily (spMap φ) D.toPre.P.A.hom hf fun e => by
    have h₁ : (U.gt e).pG.left ≫ D.toPre.P.A.hom = (thickObj R I e G).hom ≫ thick R I e := Over.w (U.gt e).pG
    rw [Category.assoc, h₁, ← Category.assoc, reduction_hom, levelMap_thick]
  let T : Over (Spec (CommRingCat.of R)) := Over.mk (spMap φ)
  let b : T ⟶ D.toPre.P.A := Over.homMk b₀ hb₁
  have hb : ∀ e, adicLevelι (I.map φ) (e + 1) ≫ b.left = reduction I x e ≫ (U.gt e).pG.left := hb₂
  choose s hs vs using fun χ => exists_gen_levels (I.map φ) hL (DegPre.gtφT D.toPre T b χ) DegPre.gtε
    (fun e => (U.gt e).t χ) (fun e => (U.gt e).t_gen χ) (reduction I x)
    (fun e => TorusCoord.formEq_of_left b (U.gt e).pG _ _ (hb e) χ) fun e z C hC => by
      rw [reduction_succ]
      exact (val_pull hC _ _ _).symm.trans (val_corr hC (U.gt_t e χ) _)
  have hm : ∀ χ χ' : D.toPre.X, LB.Gen.Corr D.toPre.P.L _ _ _ _
      (LB.mulGen D.toPre.P.L _ _ _ _ (s (χ + χ'))
        (DegPre.cubAtT D.toPre T (DegPre.cT D.toPre T χ) (DegPre.cT D.toPre T χ') b))
      (LB.mulGen D.toPre.P.L _ _ _ _ (s χ) (s χ')) := fun χ χ' => by
    refine corr_of_levels (I.map φ) hL (formEq_mult b χ χ')
      (DVR.mulGen_isGen _ _ _ _ _ _ _ (hs _) (DVR.pullGen_isGen _ _ _ _ D.toPre.cub.isGen _))
      (DVR.mulGen_isGen _ _ _ _ _ _ _ (hs _) (hs _)) fun e z C hC => ?_
    have v : ∀ α, val ((U.gt e).t α) (reduction I x e) z C = val (s α) (adicLevelι (I.map φ) (e + 1)) z C :=
      fun α => by simpa only [Category.id_comp] using vs α e _ (𝟙 _) z C hC
    have m := TorusCoord.val_t_mul (U.gt e) (reduction I x e) χ χ' z C hC
    rw [v, v, v, ← (TorusCoord.comp_eq_of_left b (U.gt e).pG _ _ (hb e)).2 χ χ'] at m
    exact (val_mul hC _ _ _).trans ((congrArg₂ (· * ·) rfl (val_pull hC _ _ _)).trans
      (m.trans (val_mul hC _ _ _).symm))
  refine ⟨⟨b, s, hs, corr_of_val hL fun y C hC => ?_, hm⟩, fun e Z r y hy => ?_⟩
  · have h := ((val_mul hC _ _ _).trans (congrArg₂ (· * ·) rfl (val_pull hC _ _ _))).symm.trans
      ((val_corr hC (hm 0 0) (𝟙 _)).trans (val_mul hC _ _ _))
    have c0 : DegPre.cT D.toPre T 0 = 1 := cPoint_zero T
    have c1 : TorusCoord.cubVal
        (𝟙 _ ≫ (lift (DegPre.cT D.toPre T 0) (lift (DegPre.cT D.toPre T 0) b)).left) y C = 1 := by
      rw [c0, Category.id_comp]
      exact (isCub_cubV D.toPre.cub hC).face 1 b
    have h' := (congrArg (_ * ·) c1).symm.trans h
    rw [add_zero, _root_.mul_one] at h'
    exact (mul_eq_left.1 h'.symm).trans (val_one _).symm
  · have w : r ≫ (Over.mk (spMap φ)).hom = (y ≫ (thickObj R I e G).hom) ≫ thick R I e := by
      rw [← Over.w x, ← Category.assoc, ← hy, Category.assoc, Over.w (fstG I e G), Category.assoc]; rfl
    obtain ⟨l, rfl⟩ := exists_factor_level I φ r _ w
    obtain rfl : y = l ≫ reduction I x e := by
      rw [← cancel_mono (fstG I e G).left, Category.assoc, reduction_fstG]
      exact hy.trans (Category.assoc _ _ _)
    exact ⟨(Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (hb e).symm).trans (Category.assoc _ _ _).symm),
      fun χ z C hC => vs χ e Z l z C hC⟩
end GlobalTheory.IntegralGt
