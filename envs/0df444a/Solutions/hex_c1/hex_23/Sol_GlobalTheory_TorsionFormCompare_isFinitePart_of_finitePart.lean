-- Prove2me | solution 1 for GlobalTheory.TorsionFormCompare.isFinitePart_of_finitePart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:42:47.402088+00:00
-- url     : https://prove2.me/submissions/c216a527-e289-4d1a-891d-ecbc2553e0db

import Mathlib
import Definitions.hex_32.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatIsoUnitGenerator
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatTorsionIsomorphism
import Definitions.hex_48.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorusExtensionOverCompleteLocalDvr
import Definitions.hex_74.hex_56.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFiniteFlatTorsionOfIsGt
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_74.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePartOfIsFinitePart
import Theorems.hex_d4.hex_a2.Thm_GlobalTheory_TorsionFormCompare_tors_iff
import Theorems.hex_b2.hex_d5.Thm_GlobalTheory_TorsionFormCompare_isPull_iff_comp
import Theorems.hex_da.hex_5d.Thm_GlobalTheory_TorsionFormCompare_exists_represents
import Theorems.hex_70.hex_ea.Thm_GlobalTheory_TorsionFormCompare_formalEq_iff
import Theorems.hex_4e.hex_d9.Thm_GlobalTheory_TorsionFormCompare_coordOf_iff
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_1a.hex_67.Thm_GlobalTheory_FormalPoint_exists_hasCoords
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_3c.hex_42.Thm_GlobalTheory_KernelNoTorsion_torsion_hom_ext
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_TorusModel_hasCoords_pull
import Theorems.hex_91.hex_94.Thm_GlobalTheory_TorusModel_isPointOf_iff_thick
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_19.hex_b4.Thm_P2M_GlobalTheory_AdicColimit_thickHom___5333c1ca172b
import Theorems.hex_27.hex_cc.Thm_P2M_GlobalTheory_KernelNoTorsion_torsionLift___104fe53c2c33
import Theorems.hex_87.hex_67.Thm_P2M_GlobalTheory_KernelNoTorsion_torsion__pow_0f791edbd64c
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionFormCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.TorusModel GlobalTheory.FormalPoint GlobalTheory.AdicColimit GlobalTheory.KernelNoTorsion IsLocalRing
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {t : SAB H (Sp R)}
namespace GlobalTheory.TorsionFormCompare
theorem _root_.solution [IsNoetherianRing R] (P : PELUnif I t) {k : ℕ} (hk : 1 ≤ k)
    (φ : FlatTorsionIsomorphism.FinitePart P k) :
    ∃ (N : Over (Sp R)) (g₀ : GtPt P.D.toPre N) (x₀ : N ⟶ t.G), FlatIsoUnitGenerator.IsFinitePart P.U.toUnifPre k N g₀ x₀ ∧
      ∀ (T : Over (Sp R)) (h : T ⟶ N) (g : FlatTorsionIsomorphism.GtTors P.D.toPre k T), GtPt.IsPull h.left g₀ g.g →
        φ.h T g = h ≫ x₀ := by
  obtain ⟨Gt, _, _, Φ, hΦ, hfin⟩ := exists_represents P.D.toPre
  let τ : ∀ {T} (h : T ⟶ torsion Gt k), FlatTorsionIsomorphism.GtTors P.D.toPre k T := fun {T} h =>
    ⟨Φ T (h ≫ torsion.ι Gt k), (tors_iff hΦ k _).2 (by rw [← MonObj.comp_pow, torsionι_pow, MonObj.comp_one])⟩
  let c₀ : FlatTorsionIsomorphism.GtTors P.D.toPre k (torsion Gt k) := ⟨Φ _ (torsion.ι Gt k), (tors_iff hΦ k _).2 (torsionι_pow Gt k)⟩
  have hτ : ∀ {T} (h : T ⟶ torsion Gt k), φ.h T (τ h) = h ≫ φ.h _ c₀ := fun h => φ.pull _ _ h c₀ (τ h) (hΦ.1 _ _ h _)
  refine ⟨torsion Gt k, c₀.g, φ.h _ c₀, ⟨(hfin k hk).1, (hfin k hk).2, c₀.tors, fun T g hg => ?_, φ.tors _ _,
    ⟨fun h h' e => ?_⟩, fun T hT x hx => ?_, (formalEq_iff _ _ _).2 ((isPointOf_iff_thick _ _ _).2 fun e => ?_)⟩,
    fun T h g hg => φ.pull _ _ h c₀ g hg⟩
  · obtain ⟨x, rfl⟩ := (Φ T).surjective g
    have hx := (tors_iff hΦ k x).1 hg
    refine ⟨torsionLift x hx, (isPull_iff_comp hΦ _ _ _).2 (torsionLift_ι _ _), fun h hh => torsion_hom_ext ?_⟩
    rw [torsionLift_ι]
    exact (isPull_iff_comp hΦ _ _ _).1 hh
  · rw [← hτ, ← hτ] at e
    exact torsion_hom_ext ((Φ _).injective (congrArg (·.g) (φ.inj _ e)))
  · obtain ⟨⟨g, hg⟩, rfl⟩ := φ.onto T hT x hx
    obtain ⟨y, rfl⟩ := (Φ T).surjective g
    exact ⟨torsionLift y ((tors_iff hΦ k y).1 hg),
      (φ.pull _ _ _ c₀ ⟨_, hg⟩ ((isPull_iff_comp hΦ _ _ _).2 (torsionLift_ι _ _))).symm⟩
  · obtain ⟨y, hy⟩ := exists_hasCoords P.U.toUnifPre e c₀.g (thickι I e (torsion Gt k))
      (thickObj R I e (torsion Gt k)).hom pullback.condition.symm
    have hy' : HasCoords P.U.toUnifPre e (τ (fstG I e (torsion Gt k))).g (𝟙 _) y :=
      (hasCoords_pull (k := fstG I e (torsion Gt k)) (hΦ.1 _ _ _ _)).1 (by rw [Category.id_comp]; exact hy)
    have hw : y ≫ (thickObj R I e t.G).hom = (thickObj R I e (torsion Gt k)).hom := by
      rw [← cancel_mono (thick R I e), Category.assoc]
      have h₁ := congrArg (· ≫ P.D.toPre.P.A.hom) hy.1
      simp only [Category.assoc, Over.w] at h₁
      exact h₁.trans pullback.condition
    have r := φ.red e (thickObj R I e (torsion Gt k)) (Over.homMk y hw) (τ (fstG I e _)) ((coordOf_iff _ _ _).2 hy')
    rw [hτ] at r
    have : thickHom I e (φ.h _ c₀) = y := by
      rw [← cancel_mono (thickι I e t.G), thickHom_ι]
      exact congrArg (·.left) r
    rw [this]
    exact hy
end GlobalTheory.TorsionFormCompare
