-- Prove2me | solution 1 for GlobalTheory.DenseGlue.exists_cmp_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:47:23.742591+00:00
-- url     : https://prove2.me/submissions/71dbcca8-1ec5-4f4e-8441-08c5cbe80d20

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoNormalisedAlongSectionRetract
import Definitions.hex_d2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDvrOfCover
import Theorems.hex_40.hex_6b.Thm_GlobalTheory_DenseGlue_exists_unit_ext
import Theorems.hex_17.hex_90.Thm_GlobalTheory_DenseGlue_gm_eq_of_pull
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_05.hex_59.Thm_GlobalTheory_GenericExtend_gm_res_pullU
import Theorems.hex_a0.hex_11.Thm_GlobalTheory_PicGlue_germ_pull_eq_stalkMap
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_WeierstrassCurve_ellPolAV_g
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ellPolAV_g
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace Opposite GlobalTheory.GenericExtend GlobalTheory.PicGlue
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.DenseGlue
namespace GlobalTheory.DenseGlue
theorem _root_.solution {X P : Scheme.{0}} [IsLocallyNoetherian X] [GlobalTheory.IsNormalScheme X] (U : X.Opens)
    [IsDominant U.ι] (p : P ⟶ X) [Smooth p] [GeometricallyIntegral p] {e : X ⟶ P} (he : e ≫ p = 𝟙 X)
    {V₁ V₂ : X.Opens} {L M : LB P} (hL : IsOn (p ⁻¹ᵁ V₁) L) (hM : IsOn (p ⁻¹ᵁ V₂) M)
    (u : Cmp (p ⁻¹ᵁ U) L M) (hu : IsoOn (p ⁻¹ᵁ U) L M u) (r : RigD e L) (r' : RigD e M)
    (hn : PicGlue.Norm e (p ⁻¹ᵁ U) L M u r r') (W : P.Opens) :
    ∃ w : Cmp W L M, ∀ x ∈ p ⁻¹ᵁ U, ∀ a b, x ∈ W → x ∈ L.U a → x ∈ M.U b →
      gm (𝟙 P) x _ (w a b) = gm (𝟙 P) x _ (u a b) := by
  let J := pullback.fst p U.ι
  have hJ : Set.range J = (p ⁻¹ᵁ U : P.Opens) := by
    rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι]; rfl
  have hJU : ∀ q, J q ∈ p ⁻¹ᵁ U := fun q ↦ by
    rw [← SetLike.mem_coe, ← hJ]; exact ⟨q, rfl⟩
  let eU : U.toScheme ⟶ pullback p U.ι := pullback.lift (U.ι ≫ e) (𝟙 _) (by simp [he])
  have w : eU ≫ J = U.ι ≫ e := pullback.lift_fst _ _ _
  have hπ : eU ≫ pullback.snd p U.ι = 𝟙 _ := pullback.lift_snd _ _ _
  have hle : ∀ c : L.ι × M.ι, J ⁻¹ᵁ (LB.div L M).U c ≤ J ⁻¹ᵁ (p ⁻¹ᵁ U ⊓ (L.U c.1 ⊓ M.U c.2)) :=
    fun c q hq ↦ ⟨hJU q, hq⟩
  let τ : ∀ c, Γ(pullback p U.ι, J ⁻¹ᵁ (LB.div L M).U c)ˣ := fun c ↦ res (hle c) (pullU J _ (u c.1 c.2))
  have hτ : Compat (LB.div L M) J τ := fun Z s z c d hc hd ↦ by
    have hc' : (s ≫ J) z ∈ L.U c.1 ⊓ M.U c.2 := hc
    have hd' : (s ≫ J) z ∈ L.U d.1 ⊓ M.U d.2 := hd
    have hU : (s ≫ J) z ∈ p ⁻¹ᵁ U := hJU _
    rw [gm_res_pullU s J z (hle c) hc, gm_res_pullU s J z (hle d) hd]
    refine Eq.trans ?_ (congrArg (· * _) (gm_div M L (s ≫ J) z c d ⟨hc', hd'⟩)).symm
    have k := congrArg (Units.map ((s ≫ J).stalkMap z).hom.toMonoidHom)
      (hu _ hU c.1 d.1 c.2 d.2 hc'.1 hd'.1 hc'.2 hd'.2)
    rw [map_mul, map_mul, ← germ_pull_eq_stalkMap _ z (p ⁻¹ᵁ U ⊓ (L.U c.1 ⊓ M.U c.2)) ⟨hU, hc'⟩,
      ← germ_pull_eq_stalkMap _ z (M.U c.2 ⊓ M.U d.2) ⟨hc'.2, hd'.2⟩,
      ← germ_pull_eq_stalkMap _ z (L.U c.1 ⊓ L.U d.1) ⟨hc'.1, hd'.1⟩,
      ← germ_pull_eq_stalkMap _ z (p ⁻¹ᵁ U ⊓ (L.U d.1 ⊓ M.U d.2)) ⟨hU, hd'⟩] at k
    rw [mul_right_comm, ← k, mul_inv_cancel_right]
  have l₁ : ∀ c : L.ι × M.ι, e ⁻¹ᵁ (LB.div L M).U c ≤ e ⁻¹ᵁ L.U c.1 := fun c y hy ↦ hy.1
  have l₂ : ∀ c : L.ι × M.ι, e ⁻¹ᵁ (LB.div L M).U c ≤ e ⁻¹ᵁ M.U c.2 := fun c y hy ↦ hy.2
  let ρ : ∀ c, Γ(X, e ⁻¹ᵁ (LB.div L M).U c)ˣ := fun c ↦ res (l₁ c) (r c.1) * (res (l₂ c) (r' c.2))⁻¹
  have H := exists_unit_ext U.ι p he (N := LB.div L M) (V := V₁ ⊓ V₂)
    (fun c x hx ↦ ⟨hL.le _ hx.1, hM.le _ hx.2⟩) (fun x hx ↦ by
      obtain ⟨a, ha⟩ := hL.cov x hx.1
      obtain ⟨b, hb⟩ := hM.cov x hx.2
      exact ⟨(a, b), ha, hb⟩) w hπ hτ (ρ := ρ) fun Z κ z c hc ↦ by
      have hc' : (κ ≫ U.ι) z ∈ e ⁻¹ᵁ (LB.div L M).U c := hc
      have hw : J ((κ ≫ eU) z) = e ((κ ≫ U.ι) z) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Category.assoc, w, Category.assoc]
      have hU : e ((κ ≫ U.ι) z) ∈ p ⁻¹ᵁ U := hw ▸ hJU _
      have hm : e ((κ ≫ U.ι) z) ∈ p ⁻¹ᵁ U ⊓ (L.U c.1 ⊓ M.U c.2) := ⟨hU, hc'⟩
      rw [gm_res_pullU (κ ≫ eU) J z (hle c) (show J ((κ ≫ eU) z) ∈ (LB.div L M).U c by rw [hw]; exact hc'), Category.assoc, w, ← Category.assoc,
        ← gm_pull (κ ≫ U.ι) e z _ hm, map_mul, map_inv, gm_res _ z (l₁ c) hc', gm_res _ z (l₂ c) hc',
        germ_pull_eq_stalkMap _ z _ hm, germ_pull_eq_stalkMap _ z _ (l₁ c hc'),
        germ_pull_eq_stalkMap _ z _ (l₂ c hc'), ← hn _ c.1 c.2 hU hc'.1 hc'.2, map_mul, mul_inv_cancel_right,
        gm_pull (𝟙 X) e ((κ ≫ U.ι) z) _ hm, Category.id_comp]
  choose σ hσ using H
  refine ⟨fun a b ↦ res inf_le_right (σ (a, b)), fun x hx a b hW ha hb ↦ ?_⟩
  obtain ⟨q, rfl⟩ : x ∈ Set.range J := by rw [hJ]; exact hx
  refine (gm_res (𝟙 P) (J q) (inf_le_right : W ⊓ (L.U a ⊓ M.U b) ≤ L.U a ⊓ M.U b) ⟨hW, ha, hb⟩ (σ (a, b))).trans ?_
  refine gm_eq_of_pull J q (O := L.U a ⊓ M.U b) (O' := p ⁻¹ᵁ U ⊓ (L.U a ⊓ M.U b)) ⟨ha, hb⟩ ⟨hx, ha, hb⟩ ?_
  have h₁ := gm_pull (𝟙 _) J q (L.U a ⊓ M.U b) ⟨ha, hb⟩ (σ (a, b))
  have h₂ := gm_res_pullU (𝟙 _) J q (hle (a, b)) ⟨ha, hb⟩ (u a b)
  rw [Category.id_comp] at h₁ h₂
  exact h₁.symm.trans ((congrArg (gm (𝟙 _) q _) (hσ (a, b))).trans h₂)
end GlobalTheory.DenseGlue
