-- Prove2me | solution 1 for GlobalTheory.smConn_model_descends
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:08:23.590863+00:00
-- url     : https://prove2.me/submissions/61186d7c-5b09-4b46-b6de-913a005404d8

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_41.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GroupSchemeMorphismDescends
import Definitions.hex_e4.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGrpSchemeDescendsToFgSubring
import Definitions.hex_a5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SmConnModelDescends
import Theorems.hex_27.hex_2b.Thm_GlobalTheory_ModelDescent_spMap_comp_eq
import Theorems.hex_78.hex_5b.Thm_GlobalTheory_ModelDescent_surjective_spMap
import Theorems.hex_69.hex_d2.Thm_GlobalTheory_ModelDescent_exists_fraction_maps
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_ModelDescent_exists_iso_descent
import Theorems.hex_e3.hex_44.Thm_GlobalTheory_ModelDescent_exists_smConn_level
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_7d.hex_96.Thm_GlobalTheory_smooth_grpScheme_descends_to_fg_subring
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
open GlobalTheory
open ModelDescent
namespace GlobalTheory
theorem _root_.solution : ∀ (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K] (R K' : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [Algebra V R] [Field K'] [Algebra R K'] [IsFractionRing R K'] [Algebra K K'], (algebraMap R K').comp (algebraMap V R) = (algebraMap K K').comp (algebraMap V K) → ∀ (A : Over (Sp K)) [GrpObj A], IsAbelianScheme A → ∀ (G' : Over (Sp R)) [GrpObj G'], SmConn G' → IsModel (L := K') A G' → ∃ s : Finset R, ∀ (W : Subalgebra V R) (_ : IsDiscreteValuationRing W), (↑s : Set R) ⊆ W → IsLocalHom W.val.toRingHom → ∃ (G : Over (Sp W)) (_ : GrpObj G) (_ : Algebra K (FractionRing W)) (ε : (Over.pullback (spMap W.val.toRingHom)).obj G ≅ G'), SmConn G ∧ IsMonHom ε.hom ∧ (algebraMap W (FractionRing W)).comp (algebraMap V W) = (algebraMap K (FractionRing W)).comp (algebraMap V K) ∧ IsModel (L := FractionRing W) A G := by
  intro V K _ _ _ _ _ _ R K' _ _ _ _ _ _ _ _ hc A _ hA G' _ ⟨hcomm, hsm, hsep, hqc, hgc⟩ ⟨e, he⟩
  classical
  obtain ⟨R₀, G₀, _, _, φ₀, -, ⟨t, ht⟩, s₁, s₂, s₃, hφ₀⟩ := GlobalTheory.smooth_grpScheme_descends_to_fg_subring R G' ∅ hsm hsep hqc
  have := hA.smooth
  have := hA.proper
  have p₁ := isGrpPullback_pullback G' (spMap (algebraMap R K'))
  have p₂ := ((isGrpPullback_of_iso e).comp (isGrpPullback_pullback A (spMap (algebraMap K K')))).congr
    (Category.id_comp _) rfl
  have p₃ := (p₁.comp hφ₀).congr (spMap_comp_eq rfl) rfl
  obtain ⟨S, hS⟩ := exists_iso_descent _ (algebraMap K K') G₀ A _ _ _ p₃ p₂
  choose num den hden hnd using fun x : K' => IsFractionRing.div_surjective R x
  refine ⟨t.image Subtype.val ∪ (S.image num ∪ S.image den), fun W hW hs hloc => ?_⟩
  have hR₀ : ∀ x : R₀, R₀.subtype x ∈ W := by
    intro x
    have hx : x ∈ Algebra.adjoin ℤ (t : Set R₀) := ht ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hs (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
    | algebraMap r => simp
    | add x y _ _ hx hy => exact map_add R₀.subtype x y ▸ add_mem hx hy
    | mul x y _ _ hx hy => exact map_mul R₀.subtype x y ▸ mul_mem hx hy
  let c : R₀ →+* W := R₀.subtype.codRestrict W hR₀
  have hsurj := surjective_spMap W.val.toRingHom Subtype.val_injective
  obtain ⟨G, iG, ε, π, hG, hε, hπ⟩ := exists_smConn_level c W.val.toRingHom G₀ G' φ₀ hφ₀
  obtain ⟨b, i, hb, hi, hib⟩ := exists_fraction_maps (L := FractionRing W) (algebraMap V W) W.val.toRingHom
    Subtype.val_injective (algebraMap K K') hc
  have hmem : ∀ x ∈ S, x ∈ i.range := by
    intro x hx
    have h₁ : num x ∈ W := hs (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
    have h₂ : den x ∈ W := hs (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
    refine ⟨algebraMap W (FractionRing W) ⟨_, h₁⟩ / algebraMap W (FractionRing W) ⟨_, h₂⟩, ?_⟩
    rw [map_div₀]
    exact (congrArg₂ (· / ·) (RingHom.congr_fun hi _) (RingHom.congr_fun hi _)).trans (hnd x)
  have hm := hS (FractionRing W) i ((algebraMap W (FractionRing W)).comp c) b
    (by rw [← RingHom.comp_assoc, hi]; rfl) hib hmem _ _
    (((isGrpPullback_pullback G (spMap (algebraMap W (FractionRing W)))).comp hπ).congr (spMap_comp_eq rfl) rfl)
  exact ⟨G, iG, b.toAlgebra, ε, hG, hε, hb, hm⟩
end GlobalTheory
