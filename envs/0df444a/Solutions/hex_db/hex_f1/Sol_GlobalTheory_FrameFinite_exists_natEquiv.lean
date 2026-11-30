-- Prove2me | solution 1 for GlobalTheory.FrameFinite.exists_natEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:07:38.659893+00:00
-- url     : https://prove2.me/submissions/bf8bf092-659d-42a9-a996-f2952efb1145

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_d7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsStableBasOfPullback
import Definitions.hex_ab.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LocallyQuasiFiniteOfTrivialOnFibres
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteOfAmpleDeterminantFramesPullback
import Theorems.hex_6e.hex_8b.Thm_GlobalTheory_FrameBasis_exists_total
import Theorems.hex_86.hex_a7.Thm_GlobalTheory_FrameBasis_gs_pull_apply
import Theorems.hex_4c.hex_ce.Thm_GlobalTheory_GeomPointSections_PullRel_unique_left
import Theorems.hex_ad.hex_bc.Thm_GlobalTheory_GeomPointSections_exists_secEquiv
import Theorems.hex_27.hex_72.Thm_GlobalTheory_GeomPointSections_pw_comp
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameFinite
open GlobalTheory.SecAff GlobalTheory.LN GlobalTheory.ThetaAct GlobalTheory.GeomPointSections GlobalTheory.FrameBasis
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {A : Over S} {A' : Over S'} {g : A'.left ⟶ A.left}
  [GrpObj A] [GrpObj A'] {L : LB A.left} {L' : LB A'.left} {w : LB.Iso L' (L.pull g)}
namespace GlobalTheory.FrameFinite
theorem _root_.solution (hg : IsPullback g A'.hom A.hom f) (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB) (a : ℤ) :
    ∃ Φ : ∀ T : Over S', SecM A' L' a T ≃+ SecM A L a ((Over.map f).obj T),
      (∀ (T : Over S') (c : Γ(T.left, ⊤)) x, Φ T (c • x) = (show Γ(((Over.map f).obj T).left, ⊤) from c) • Φ T x) ∧
      ∀ (T T₀ : Over S') (u : T ⟶ T₀) x, Φ T (pull A' L' a u x) = pull A L a ((Over.map f).map u) (Φ T₀ x) := by
  choose h hi f₁ s₁ using fun T : Over S' =>
    exists_total hg ((Over.map f).obj T) T (𝟙 _) (Category.id_comp _).symm
  choose E hE R using fun T : Over S' =>
    exists_secEquiv hw hL hL' (IsIso.inv_hom_id (h T)) (IsIso.hom_inv_id (h T)) (s₁ T).symm (fun c => c)
      (fun c => congrArg (fun q => q.appTop.hom c) ((f₁ T).trans (Category.comp_id _))) a
  refine ⟨E, hE, fun T T₀ u x => ?_⟩
  have nat : h T ≫ ((Over.map f).map u ▷ A).left = (u ▷ A').left ≫ h T₀ := by
    apply pullback.hom_ext
    · change (h T ≫ ((Over.map f).map u ▷ A).left) ≫ (fst _ A).left =
        ((u ▷ A').left ≫ h T₀) ≫ (fst ((Over.map f).obj T₀) A).left
      rw [Category.assoc, whisker_fst_left, ← Category.assoc, f₁, Category.assoc, Category.assoc, f₁,
        ← Category.assoc (u ▷ A').left, whisker_fst_left]
      simp
    · change (h T ≫ ((Over.map f).map u ▷ A).left) ≫ (snd _ A).left =
        ((u ▷ A').left ≫ h T₀) ≫ (snd ((Over.map f).obj T₀) A).left
      rw [Category.assoc, whisker_snd_left, s₁, Category.assoc, s₁, ← Category.assoc, whisker_snd_left]
  refine Subtype.ext ((R T _).unique_left hL' (IsIso.inv_hom_id (h T)) fun Z r z p q hp hq => ?_)
  rw [gs_pull_apply ((Over.map f).map u) _ (r ≫ h T) z p hp, gs_pull_apply u _ r z q hq, Category.assoc, nat,
    ← Category.assoc, R T₀ x Z (r ≫ (u ▷ A').left) z p q ?_ (chart_le A' L' a u q hq), ← pw_comp]
  · simp only [whisker_snd_left]
  · exact (congrArg (fun φ => φ (r z) ∈ LB.wchart L (fun _ : Fin 1 => (snd ((Over.map f).obj T₀) A).left) p)
      nat).mp (chart_le A L a ((Over.map f).map u) p hp)
end GlobalTheory.FrameFinite
