-- Prove2me | solution 2 for GlobalTheory.LevActs.levelActs_of_raises
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:16:15.717251+00:00
-- url     : https://prove2.me/submissions/b8ef654c-25e9-425a-b4df-60b7fe0f0eec

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_84.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapToUniversalObjectUnique
import Definitions.hex_00.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimilitudeOfAutModLevelIdeal
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_7b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelAutActsOnRaisedModel
import Theorems.hex_22.hex_0c.Thm_GlobalTheory_LevActs_extendsAut_up
import Theorems.hex_7c.hex_94.Thm_GlobalTheory_LevActs_extendsAut_of_isEmpty
import Theorems.hex_5d.hex_d7.Thm_GlobalTheory_LevActs_mono_spMap
import Theorems.hex_65.hex_52.Thm_GlobalTheory_LevActs_eta_zero
import Theorems.hex_22.hex_83.Thm_GlobalTheory_LevActs_eta_nsmul
import Theorems.hex_44.hex_61.Thm_GlobalTheory_LevActs_mem_of_eta_eq_one
import Theorems.hex_b3.hex_46.Thm_GlobalTheory_LevActs_map_unique
import Theorems.hex_08.hex_c9.Thm_GlobalTheory_LevActs_isReduced_XF
import Theorems.hex_04.hex_d6.Thm_GlobalTheory_LevActs_exists_aut
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LevelTwist_twist_ev
import Theorems.hex_ca.hex_c1.Thm_GlobalTheory_Models_Cpt_openImmersion_comp_structure_eq_generic
import Theorems.hex_2d.hex_a3.Thm_GlobalTheory_ObjMaps_exists_sab_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c6.hex_b9.Thm_GlobalTheory_SimMb_exists_left_inv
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
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.LevelTwist.twist_ev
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
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.LevActs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H}
namespace GlobalTheory.LevActs
theorem _root_.solution : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), 1 ≤ D.p + D.q → ∀ (l₀ : Level H) (B : BaseModel T l₀) (l : Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model (Xo l) c β), l₀.Dvd l → IsDedFrac β → Raises B Y → Y.LevelActs := by
  intro hL _ _ E _ _ _ H D Xo n N T hD l₀ B l c O _ β Y hl hβ hR r ν gM gA hr hM _
  obtain ⟨b, r', ν', -, hlev, ⟨a⟩⟩ := hR
  change (ofModel Y).ExtendsAut r ν
  rcases isEmpty_or_nonempty ((Xo l).XF c) with _ | _
  · exact extendsAut_of_isEmpty _ r ν
  have hinj : ∀ x, gM x ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La) → x ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La) := by
    intro x hx
    refine mem_of_eta_eq_one Y.oF (Over.OverMorphism.ext ?_)
    rw [← cancel_epi r.hom, ← hM x, ← eta_zero Y.oF, ← hM 0, map_zero, eta_zero, Y.oF.eta_ker _ hx]
  obtain ⟨h, hh⟩ := SimMb.exists_left_inv D l gM hinj
  have hinj₀ : ∀ x, gM x ∈ l₀.Mb • (⊤ : Submodule (𝓞 E) D.La) → x ∈ l₀.Mb • (⊤ : Submodule (𝓞 E) D.La) := by
    intro x hx
    simpa using sub_mem (LevelTwist.map_mem_smul_top h _ hx) (Submodule.smul_mono hl.2.1 le_rfl (hh x))
  obtain ⟨e, ν₀, he, hν₀⟩ := exists_aut hL hD B.A_one (Xo l₀) gM hinj₀
  obtain ⟨n₁, hn₁⟩ := ObjMaps.exists_sab_comp ν' ν
  obtain ⟨n₂, hn₂⟩ := ObjMaps.exists_sab_comp ν₀ ν'
  have hs : (r.hom ≫ r') ≫ (Xo l₀).s = (r' ≫ e.hom) ≫ (Xo l₀).s := by
    have := mono_spMap B.A_one B.β B.β_inc
    have h₁ : (r' ≫ (Xo l₀).s) ≫ spMap B.β = pullback.snd _ _ ≫ spMap β ≫ spMap b := by
      rw [Category.assoc, ← Cpt.openImmersion_comp_structure_eq_generic B.C, ← Category.assoc, ← a.j_comm, Category.assoc, a.π_over,
        ← Category.assoc, Cpt.openImmersion_comp_structure_eq_generic, Category.assoc]
    rw [Category.assoc, Category.assoc, he, ← cancel_mono (spMap B.β), Category.assoc, h₁, ← Category.assoc, hr]
  obtain ⟨k₁, k₂⟩ := map_unique hL B.A_one (Xo l₀) (isReduced_XF _ c) n₁ n₂ hs fun x =>
    ⟨Y.oF.eta (gM x) ^ (l.M / l₀.M), by
      rw [hn₁, ← Category.assoc, ← eta_nsmul, ← map_nsmul, hM, eta_nsmul, Category.assoc, hlev.1, Category.assoc],
      by rw [hn₂, ← Category.assoc, hlev.1, Category.assoc, hν₀, Category.assoc]⟩
  exact extendsAut_up a hβ r ν e ν₀ hr k₁ (hn₁.symm.trans (k₂.trans hn₂)) (B.acts e ν₀ gM he hν₀)
end GlobalTheory.LevActs
