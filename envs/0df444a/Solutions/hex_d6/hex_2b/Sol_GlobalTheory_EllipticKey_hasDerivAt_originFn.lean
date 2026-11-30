-- Prove2me | solution 1 for GlobalTheory.EllipticKey.hasDerivAt_originFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:23:30.412126+00:00
-- url     : https://prove2.me/submissions/cca65e5e-b9fb-4b5f-ac5a-2d3dec848d69

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_11.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInIsoElliptic
import Definitions.hex_9f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableAtDerivAtZero
import Definitions.hex_69.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConstOfSqMulTendstoZero
import Definitions.hex_55.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPeriodPairOfLatticeInLine
import Definitions.hex_b4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsWeierstrassCoordinatesOnLine
import Definitions.hex_af.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEqLatticeCurve
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_ef.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEllipticKeyDataValueEqDiscriminant
import Theorems.hex_cf.hex_a7.Thm_GlobalTheory_EllipticKey_hasDerivAt_of_eq_unit_mul
import Theorems.hex_77.hex_35.Thm_GlobalTheory_EllipticKey_ex_zero_left
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_ed.hex_5f.Thm_GlobalTheory_TangentOrigin_ex_zero_left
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
import Theorems.hex_39.hex_1b.Thm_GlobalTheory_WeierstrassCurve_originValue_originParam
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_65.hex_fe.Thm_GlobalTheory_top_le_preimage_mono
import Theorems.hex_51.hex_a2.Thm_P2M_GlobalTheory_valAt__appLE_1af07a5a9e22
import Theorems.hex_3c.hex_ae.Thm_P2M_GlobalTheory_valAt__comp_7a5ff8fa895a
import Theorems.hex_72.hex_49.Thm_P2M_GlobalTheory_valAt__eq_valAt_cd16e0b92c48
import Theorems.hex_3f.hex_06.Thm_P2M_GlobalTheory_valAt__mul_dca2439ccec2
import Theorems.hex_36.hex_3f.Thm_P2M_GlobalTheory_valAt__res_db2aea6d876c
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.EllipticKey
open Filter Topology GlobalTheory.WeierstrassCurve
namespace GlobalTheory.EllipticKey
theorem _root_.solution {R : Type} [CommRing R] (W : WeierstrassCurve R) (s : R →+* ℂ) {A : Over (Sp ℂ)} [GrpObj A]
    {L : LB A.left} (hL : L.IsLB) {g : ℕ} (u : HolUnif A L g) (φ : A.left ⟶ scheme W)
    (he : eSec A ≫ φ = spMap s ≫ zero W) (w : LB.Iso L ((originLB W).pull φ)) (th : L.Sec) (θ : (Fin g → ℂ) → ℂ)
    (hθ : u.IsFn th θ)
    (hth : ∀ (j : ((originLB W).pull φ).ι) (i : L.ι)
      (h : ((originLB W).pull φ).U j ⊓ L.U i ≤ φ ⁻¹ᵁ (originLB W).U (j PUnit.unit)),
      (φ.appLE _ _ h).hom ((originSec W).f (j PUnit.unit)) =
        (show Γ(A.left, ((originLB W).pull φ).U j ⊓ L.U i) from (w.s (j, i)).val) * resG _ inf_le_right (th.f i))
    (hrig : ∀ j i, ⊤ ≤ eSec A ⁻¹ᵁ (((originLB W).pull φ).U j ⊓ L.U i) →
      valAt' (eSec A) (((originLB W).pull φ).U j ⊓ L.U i) (w.s (j, i)).val * u.fr i 0 = 1)
    (v : epsR ℂ ⟶ A)
    (h : IsUnimodularSol (W.map ((algebraMap ℂ (DualNumber ℂ)).comp s)) ![DualNumber.eps, -1, 0])
    (hv : v.left ≫ φ = ptHom W ((algebraMap ℂ (DualNumber ℂ)).comp s) ![DualNumber.eps, -1, 0] h)
    (w₀ : Fin g → ℂ) (hd : u.IsDiff w₀ v) : HasDerivAt (fun t : ℂ => θ (t • w₀)) (-1) 0 := by
  have h0 := ex_zero_left u
  obtain ⟨i, hi⟩ : ∃ i, eSec A (default : PrimeSpectrum ℂ) ∈ L.U i :=
    TopologicalSpace.Opens.mem_iSup.1 (hL.cover.ge (Set.mem_univ _))
  let j : ((originLB W).pull φ).ι := fun _ => true
  let V : A.left.Opens := ((originLB W).pull φ).U j ⊓ L.U i
  have hV : V ≤ φ ⁻¹ᵁ originOpen W := inf_le_left.trans (LB.wchart_le (originLB W) (fun _ => φ) j PUnit.unit)
  have hz : ⊤ ≤ (eSec A ≫ φ) ⁻¹ᵁ originOpen W := by
    rw [he, Scheme.Hom.comp_preimage, zero_preimage_originOpen]
    exact le_rfl
  have hV0 : ⊤ ≤ eSec A ⁻¹ᵁ V := (top_le_preimage_iff_mem _ _).2
    ⟨Set.mem_iInter.2 fun _ => (top_le_preimage_iff_mem _ _).1 hz, hi⟩
  have hn : ∀ U : A.left.Opens, V ≤ U → {z | ⊤ ≤ (u.ex z).left ⁻¹ᵁ U} ∈ 𝓝 (0 : Fin g → ℂ) := fun U hU =>
    (u.hol U 0).1.mem_nhds (by rw [Set.mem_setOf_eq, h0]; exact top_le_preimage_mono _ hU hV0)
  let U₁ : A.left.Opens := φ ⁻¹ᵁ coordOpen W 1
  have hV1 : V ≤ U₁ := hV.trans (φ.preimage_mono (originOpen_le W))
  let f : Γ(A.left, U₁) := (φ.app (coordOpen W 1)).hom (ratio W 1 0)
  have hf : ∀ x : Sp ℂ ⟶ A.left, ⊤ ≤ x ⁻¹ᵁ V →
      valAt' x U₁ f = valAt' (x ≫ φ) (originOpen W) (originParam W) := fun x hx =>
    (valAt'_comp x φ _ _).trans (valAt'_res (x ≫ φ) (originOpen_le W) (ratio W 1 0)
      (top_le_preimage_mono x hV hx)).symm
  have key := hasDerivAt_of_eq_unit_mul (Z := fun z => valAt' (u.ex z).left U₁ f)
    (e := fun z => valAt' (u.ex z).left V (w.s (j, i)).val * u.fr i z) (θ := θ)
    ((u.hol U₁ f).2.differentiableAt (hn _ hV1))
    (((u.hol V _).2.differentiableAt (hn _ le_rfl)).mul ((u.fr_hol i).differentiableAt (hn _ inf_le_right)))
    ?_ (by simp only [h0]; exact hrig j i hV0) ?_ w₀
  · have h1 : ⊤ ≤ ptHom W ((algebraMap ℂ (DualNumber ℂ)).comp s) ![DualNumber.eps, -1, 0] h ⁻¹ᵁ coordOpen W 1 := by
      rw [ptHom_preimage_coordOpen]
      intro p _ hp
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hp isUnit_one.neg)
    have h2 : ⊤ ≤ v.left ⁻¹ᵁ U₁ := by
      rw [← Scheme.Hom.comp_preimage, hv]
      exact h1
    rw [← hd _ h2] at key
    have e := evalPt_ptHom_ratioOn_mul _ _ h le_rfl h1 0
    have e2 : ∀ (k : Sp (DualNumber ℂ) ⟶ scheme W) (hk : ⊤ ≤ k ⁻¹ᵁ coordOpen W 1),
        v.left ≫ φ = k → (v.left.appLE U₁ ⊤ h2).hom f = (k.appLE (coordOpen W 1) ⊤ hk).hom (ratio W 1 0) := by
      rintro _ hk rfl
      rw [Scheme.Hom.comp_appLE]
      rfl
    rw [e2 _ h1 hv] at key
    have e3 := congrArg TrivSqZeroExt.snd e
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, _root_.mul_one,
      TrivSqZeroExt.snd_neg, DualNumber.snd_eps] at e3
    exact (neg_eq_iff_eq_neg.1 e3) ▸ key
  · filter_upwards [hn V le_rfl] with z hz
    have e := congrArg (valAt' (u.ex z).left V) (hth j i hV)
    rw [hf _ hz, _root_.mul_assoc, mul_comm _ (θ z), ← hθ i z (top_le_preimage_mono _ inf_le_right hz),
      ← valAt'_res _ (inf_le_right : V ≤ L.U i) _ hz]
    exact (valAt'_appLE _ φ _ V hV _ hz).symm.trans (e.trans (valAt'_mul _ V _ _))
  · beta_reduce
    rw [h0, hf _ hV0, valAt'_eq_valAt _ hz]
    have k : ∀ (x : Sp ℂ ⟶ scheme W) (hx : ⊤ ≤ x ⁻¹ᵁ originOpen W), x = spMap s ≫ zero W →
        TangentOrigin.evalPt x _ hx (originParam W) = 0 := by
      rintro _ hx rfl
      rw [TangentOrigin.evalPt_spMap_comp _ _ _ (zero_preimage_originOpen W).ge]
      exact (congrArg _ (originValue_originParam W)).trans (map_zero _)
    exact k _ hz he
end GlobalTheory.EllipticKey
