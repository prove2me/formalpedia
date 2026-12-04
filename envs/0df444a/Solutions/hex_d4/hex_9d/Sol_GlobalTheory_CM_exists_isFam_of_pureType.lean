-- Prove2me | solution 1 for GlobalTheory.CM.exists_isFam_of_pureType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:18:03.235489+00:00
-- url     : https://prove2.me/submissions/daf68ca9-ae22-472f-9c03-c2519b7695bf

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmCurveHomFamilyToFibreAtPeriod
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_59.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsCMPairingFamilyOfPolarisationDiagonalComplexStatement
import Definitions.hex_95.hex_98.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilPairingEqOfIsomorphicCubePairings
import Definitions.hex_75.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilEqIffHermFormEqComplex
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TwoMulEqOfIsTypeFn
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_39.hex_bd.Def_Development_AbelianVarietyTheory_Statements_HyperbolicHypotheses_HypothesesInhabitedHyperbolic
import Definitions.hex_cd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHomFamilyOfPureTypeComplexTriple
import Theorems.hex_bc.hex_e1.Thm_GlobalTheory_CM_PureTriple_exists_datum_period
import Theorems.hex_ac.hex_83.Thm_GlobalTheory_CM_PureTriple_exists_isHomFamily
import Theorems.hex_fe.hex_da.Thm_GlobalTheory_CM_PureTriple_ontoAt_of_span
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_93.hex_87.Thm_GlobalTheory_AllClasses_exists_isTypeFn
import Theorems.hex_55.hex_38.Thm_GlobalTheory_CM_LieChar_ell_char
import Theorems.hex_11.hex_13.Thm_GlobalTheory_CM_exists_hermitianPairing_eq_im_mul_pureType
import Theorems.hex_ba.hex_5b.Thm_GlobalTheory_CM_two_mul_sub_one_sq_of_ringHom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_ce.hex_c1.Thm_GlobalTheory_PureType_exists_isThetaUnif
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_0e.hex_2d.Thm_GlobalTheory_T_isCMPairingFamily_of_polarisationDiagonal_complex
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_15.hex_99.Thm_GlobalTheory_polFibre_id_comp_cancel
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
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
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM
open PureTriple PureType
namespace GlobalTheory.CM
theorem _root_.solution : ThetaUnifAV → Out.Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (ω : ℂ) (C : Ell H ℂ ω) (T : PAT H (Sp ℂ)) (r : ℕ), C.IsPrincipalAt (RingHom.id ℂ) → HasType H T.t.act (2 * ω - 1) r 0 → ∃ (D : Datum H) (ε : ℤˣ) (h : D.La → D.La → OK H) (ψ : (⊤ : Submodule (𝓞 E) D.La) → (C.P.A ⟶ T.t.G)), D.p + D.q = r ∧ IsKForm D ε h ∧ (∀ x : D.La, x ≠ 0 → 0 < (ε : ℤ) * D.EF (H.w0 • x) x) ∧ IsFam C T h ⊤ ψ ∧ OntoAt ψ (spMap (RingHom.id ℂ)) := by
  intro hT hL E _ _ _ H ω C T r hC hT₀
  have hid : spMap (RingHom.id ℂ) = 𝟙 _ := Spec.map_id _
  have hdet := hT₀ ℂ (RingHom.id ℂ) Function.injective_id
  rw [hid] at hdet ⊢
  obtain ⟨τ, hτ, -⟩ := LieChar.ell_char E H ℂ ω C
  have hρ : (2 * ω - 1) ^ 2 = -(H.d : ℂ) := hτ ▸ two_mul_sub_one_sq_of_ringHom τ
  have hsq : ∀ τ : 𝓞 E →+* ℂ, τ H.rt ^ 2 = -(H.d : ℂ) := fun τ => by
    rw [← map_pow, H.rt_sq, map_neg, map_natCast]
  have hd : (H.d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 H.d_prime.pos.ne'
  obtain ⟨p, q, hpq, hdet', hpure⟩ : ∃ p q : ℕ, p + q = r ∧
      (∀ τ : 𝓞 E →+* ℂ, (τ H.rt = H.rt0 → LieMult T.t.act (𝟙 (Sp ℂ)) τ p) ∧
        (τ H.rt ≠ H.rt0 → LieMult T.t.act (𝟙 (Sp ℂ)) τ q)) ∧
      ∀ τ : E →+* ℂ, τ (H.rt : E) ≠ 2 * ω - 1 → (τ (H.rt : E) = H.rt0 → p = 0) ∧ (τ (H.rt : E) ≠ H.rt0 → q = 0) := by
    by_cases h0 : 2 * ω - 1 = H.rt0
    · exact ⟨r, 0, rfl, h0 ▸ hdet, fun τ h => ⟨fun h' => absurd (h'.trans h0.symm) h, fun _ => rfl⟩⟩
    · have h1 := (sq_eq_sq_iff_eq_or_eq_neg.1 (hρ.trans H.sqrt_neg_disc_sq.symm)).resolve_left h0
      have h2 : ∀ τ : 𝓞 E →+* ℂ, τ H.rt ≠ H.rt0 → τ H.rt = 2 * ω - 1 := fun τ h =>
        ((sq_eq_sq_iff_eq_or_eq_neg.1 ((hsq τ).trans H.sqrt_neg_disc_sq.symm)).resolve_left h).trans h1.symm
      exact ⟨0, r, zero_add r, fun τ => ⟨fun h => (hdet τ).2 fun h' => h0 (h'.symm.trans h),
        fun h => (hdet τ).1 (h2 τ h)⟩,
        fun τ h => ⟨fun _ => rfl, fun h' => absurd (h2 (τ.comp (algebraMap (𝓞 E) E)) h') h⟩⟩
  obtain ⟨g, ty, hty⟩ := AllClasses.exists_isTypeFn H p q
  obtain ⟨u, Hm, χ, -, hAH, -, hD, hθ, -⟩ := exists_isThetaUnif hT T.pol
  obtain ⟨D, Pe, F, hp, hq, hP, hF, hE, hact⟩ := exists_datum_period hT hL T hty hdet' u hAH
  have hlat : ∀ a : D.La, a ∈ lat hP (2 * ω - 1) := fun a j hj => by
    exfalso
    have : Nonempty {i // ty i = ty j} := ⟨⟨j, rfl⟩⟩
    by_cases h : ty j (H.rt : E) = H.rt0
    · exact Nat.card_pos.ne' (((hty _).1 h).trans ((hpure _ hj).1 h))
    · exact Nat.card_pos.ne' (((hty _).2 h).trans ((hpure _ hj).2 h))
  obtain ⟨u₀, hu₀⟩ := exists_isThetaUnif hT C.P
  obtain ⟨c, hc, hΛ⟩ := hC C.P (𝟙 _) (polFibre_id_comp_cancel.1 ℂ C.P C.v).1 u₀
  obtain ⟨φ, hφ, hφe⟩ := exists_isHomFamily T u hAH hD (fun k => (hθ k).1) F hP hF hE hact u₀ C.dim hu₀ hc hΛ hρ ⊤
    fun a => hlat a
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, 0 < ((ε : ℤ) : ℝ) * ω.im := by
    have him : ω.im ≠ 0 := fun h => by
      have e := congrArg Complex.re hρ
      have hd : (0 : ℝ) < H.d := Nat.cast_pos.2 H.d_prime.pos
      simp [pow_two, h] at e
      nlinarith [mul_self_nonneg (2 * ω.re - 1)]
    rcases lt_or_gt_of_ne him with h | h
    · exact ⟨-1, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  have hpos : ∀ x : D.La, x ≠ 0 → 0 < (ε : ℤ) * D.EF (H.w0 • x) x := fun x h0 => by
    obtain ⟨s, hs, e⟩ := exists_hermitianPairing_eq_im_mul_pureType hP (hlat x) h0
    have : (0 : ℝ) < ((ε : ℤ) : ℝ) * (D.EF (H.w0 • x) x : ℤ) := by
      rw [e, ← _root_.mul_assoc]
      exact mul_pos hε hs
    exact_mod_cast this
  let h : D.La → D.La → OK H := fun x y =>
    (((ε : ℤ) * (D.EF (H.w0 • x) y - D.EF x y) : ℤ) : OK H) + (((ε : ℤ) * D.EF x y : ℤ) : OK H) * wK H
  have hh : IsKForm D ε h := fun x y => by
    simp only [h, wK, Subalgebra.coe_add, Subalgebra.coe_mul, SubringClass.coe_intCast]
  refine ⟨D, ε, h, φ, by rw [hp, hq, hpq], hh, hpos,
    GlobalTheory.T.isCMPairingFamily_of_polarisationDiagonal_complex hT hL E H ω C D ε h T ⊤ φ hh (fun x _ => hpos x) (hφ _ (C.basis.1 0)), ?_⟩
  refine ontoAt_of_span u φ (fun a => F (Pe a)) ?_ (fun z => u₀.ex fun _ => c * z) fun a z => by rw [hφe, map_smul]
  have e : (Set.range fun a : (⊤ : Submodule (𝓞 E) D.La) => F (Pe a)) = F.toLinearMap '' Set.range Pe := by
    ext z
    exact ⟨by rintro ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, rfl⟩, by rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨⟨a, trivial⟩, rfl⟩⟩
  have e' : Submodule.span ℂ (Set.range Pe) = ⊤ :=
    top_le_iff.1 fun z _ => Submodule.span_subset_span ℝ ℂ _ (hP.2.2.2.1 ▸ Submodule.mem_top : z ∈ Submodule.span ℝ _)
  rw [e, ← Submodule.map_span, e', Submodule.map_top, LinearEquiv.range]
end GlobalTheory.CM
