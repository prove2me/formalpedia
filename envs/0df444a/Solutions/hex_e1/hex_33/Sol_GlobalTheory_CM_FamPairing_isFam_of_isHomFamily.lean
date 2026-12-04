-- Prove2me | solution 1 for GlobalTheory.CM.FamPairing.isFam_of_isHomFamily
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:54:45.829616+00:00
-- url     : https://prove2.me/submissions/b4551229-2f27-4bb0-8ab5-47fe40605962

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_30.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPullEqOfLbIsoPow
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfSumEmbeddingMul
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_51.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilEqIffHermFormEqComplexStatement
import Definitions.hex_88.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LambdaBundleIsoOfWeilPairingCompatibleStatement
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsCMPairingFamilyOfPolarisationDiagonalComplex
import Theorems.hex_a3.hex_bd.Thm_GlobalTheory_CM_FamPairing_polarise
import Theorems.hex_65.hex_4d.Thm_GlobalTheory_CM_FamPairing_smul_of_rt
import Theorems.hex_5d.hex_75.Thm_GlobalTheory_CM_FamPairing_char_sq
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_bb.hex_8e.Thm_GlobalTheory_AppellHumbertTrivial_hermForm_smul_left
import Theorems.hex_e9.hex_36.Thm_GlobalTheory_AppellHumbertTrivial_hermForm_smul_right
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_55.hex_38.Thm_GlobalTheory_CM_LieChar_ell_char
import Theorems.hex_65.hex_92.Thm_GlobalTheory_CM_LieChar_isLieComb_mul
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_fb.hex_3b.Thm_GlobalTheory_EigenNorm_hermForm_smul_left
import Theorems.hex_f6.hex_a8.Thm_GlobalTheory_EigenNorm_hermForm_smul_right
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_a8.hex_b5.Thm_GlobalTheory_HomLinear_exists_linear_of_isMonHom
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_c3.hex_d8.Thm_GlobalTheory_T_lambdaBundleIso_of_weilPairing_compatible
import Theorems.hex_8d.hex_81.Thm_GlobalTheory_T_weilEq_iff_hermForm_eq_complex
import Theorems.hex_5e.hex_3a.Thm_GlobalTheory_UnifDifferential_isDiff_of_isLieComb
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_4f.hex_41.Thm_GlobalTheory_hermForm_pull_eq_of_lbIso_pow
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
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
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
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
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.FamPairing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CM.FamPairing
theorem _root_.solution : ThetaUnifAV → Out.Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (ω : ℂ) (C : Ell H ℂ ω) (D : Datum H) (ε : ℤˣ) (h : D.La → D.La → OK H) (T : PAT H (Sp ℂ)) (L : Submodule (𝓞 E) D.La) (ψ : L → (C.P.A ⟶ T.t.G)), IsKForm D ε h → (∀ x ∈ L, x ≠ 0 → 0 < (ε : ℤ) * D.EF (H.w0 • x) x) → PureType.IsHomFamily T.t C.P.A C.P.L C.v L (2 * ω - 1) Set.univ ψ → IsFam C T h L ψ := by
  intro hTh hLaws E _ _ _ H ω C D ε h T L ψ hK hpos hF
  obtain ⟨hmon, hadd, hlin, hrt, hpow⟩ := hF
  obtain ⟨rigC, hrigC⟩ := C.P.rigid
  obtain ⟨rigT, hrigT⟩ := T.pol.rigid
  obtain ⟨uC, HC, χC, EfC, hAHC, -, hdC1, hdC2, -, -, -, -, -⟩ := hTh C.P rigC hrigC
  obtain ⟨uT, HT, χT, EfT, hAHT, -, hdT1, hdT2, -, -, -, -, -⟩ := hTh T.pol rigT hrigT
  have hlift := fun a => GlobalTheory.HomLinear.exists_linear_of_isMonHom C.P.A T.pol.A C.P.isAb T.pol.isAb C.P.L T.pol.L
    C.P.g T.pol.g uC uT hdT1 hdT2 (ψ a) (hmon a)
  choose F hFex hFΛ hFdiff hFuniq using hlift
  have hvt : IsTangent C.v := C.basis.1 0
  obtain ⟨wv, hwv, -⟩ := hdC1 C.v hvt
  obtain ⟨τ₀, hτ₀, hτ₀c⟩ := GlobalTheory.CM.LieChar.ell_char E H ℂ ω C

  have span : ∀ z : Fin C.P.g → ℂ, ∃ s : ℂ, z = s • wv := by
    intro z
    obtain ⟨vz, ⟨hvz, hdz⟩, -⟩ := hdC2 z
    obtain ⟨cc, hcc, -⟩ := C.basis.2 vz hvz
    have hd := GlobalTheory.UnifDifferential.isDiff_of_isLieComb C.P.A C.P.L C.P.g 1 uC ![wv] ![C.v] cc vz
      (fun i => by fin_cases i; exact hvt) (fun i => by fin_cases i; exact hwv) hcc
    refine ⟨cc 0, ?_⟩
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hd
    exact (hdC1 vz hvz).unique hdz hd

  have hG : ∀ c : OK H, ∃ G : (Fin C.P.g → ℂ) →ₗ[ℂ] (Fin C.P.g → ℂ),
      (∀ z, uC.ex (G z) = uC.ex z ≫ C.act.act c) ∧ G wv = τ₀ c • wv := by
    intro c
    obtain ⟨G, hGex, -, hGdiff, -⟩ := GlobalTheory.HomLinear.exists_linear_of_isMonHom C.P.A C.P.A C.P.isAb C.P.isAb C.P.L C.P.L
      C.P.g C.P.g uC uC hdC1 hdC2 (C.act.act c) (C.act.hom c)
    refine ⟨G, hGex, ?_⟩
    obtain ⟨ht, hd1⟩ := hGdiff wv C.v hvt hwv
    have hd2 := GlobalTheory.UnifDifferential.isDiff_of_isLieComb C.P.A C.P.L C.P.g 1 uC ![wv] ![C.v] ![τ₀ c] _
      (fun i => by fin_cases i; exact hvt) (fun i => by fin_cases i; exact hwv) (hτ₀c c)
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hd2
    exact (hdC1 _ ht).unique hd1 hd2

  set x : L → (Fin T.pol.g → ℂ) := fun a => F a wv with hxdef
  have hxd : ∀ a, uT.IsDiff (x a) (C.v ≫ ψ a) ∧ IsTangent (C.v ≫ ψ a) := fun a =>
    ⟨(hFdiff a wv C.v hvt hwv).2, (hFdiff a wv C.v hvt hwv).1⟩
  have hxadd : ∀ a b, x (a + b) = x a + x b := by
    intro a b
    have hm : C.v ≫ ψ (a + b) = (C.v ≫ ψ a) * (C.v ≫ ψ b) := by
      rw [hadd]
      exact MonObj.comp_mul _ _ _
    have hd := GlobalTheory.UnifDifferential.isDiff_of_isLieComb T.pol.A T.pol.L T.pol.g 2 uT ![x a, x b]
      ![C.v ≫ ψ a, C.v ≫ ψ b] ![1, 1] _
      (fun i => by fin_cases i; exacts [(hxd a).2, (hxd b).2])
      (fun i => by fin_cases i; exacts [(hxd a).1, (hxd b).1])
      (GlobalTheory.CM.LieChar.isLieComb_mul (C.v ≫ ψ a) (C.v ≫ ψ b))
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul] at hd
    rw [← hm] at hd
    exact (hdT1 _ (hxd (a + b)).2).unique (hxd (a + b)).1 hd
  have hxrt : ∀ a, x (H.rt • a) = (2 * ω - 1) • x a := by
    intro a
    have hd := GlobalTheory.UnifDifferential.isDiff_of_isLieComb T.pol.A T.pol.L T.pol.g 1 uT ![x a]
      ![C.v ≫ ψ a] ![2 * ω - 1] _
      (fun i => by fin_cases i; exact (hxd a).2) (fun i => by fin_cases i; exact (hxd a).1) (hrt a)
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hd
    have e : C.v ≫ ψ (H.rt • a) = C.v ≫ ψ a ≫ T.t.act.act H.rt := by rw [hlin]
    rw [← e] at hd
    exact (hdT1 _ (hxd (H.rt • a)).2).unique (hxd (H.rt • a)).1 hd
  have hω : (2 * ω - 1) ^ 2 = -(H.d : ℂ) := char_sq ω τ₀ hτ₀
  have hxc : ∀ (c : OK H) (a : L), x ((c : 𝓞 E) • a) = τ₀ c • x a :=
    fun c a => smul_of_rt ω τ₀ hτ₀ x hxadd hxrt c a

  have hFs : ∀ a (s : ℂ), F a (s • wv) = s • x a := fun a s => by rw [map_smul]

  have hq : ∀ a : L, hermForm HT (x a) (x a) =
      (D.EF (H.w0 • (a : D.La)) a : ℂ) * ((ε : ℤ) * hermForm HC wv wv) := by
    intro a
    obtain ⟨N, hN, hiso⟩ := hpow a (Set.mem_univ a)
    have hp := GlobalTheory.hermForm_pull_eq_of_lbIso_pow C.P.A T.pol.A C.P.L T.pol.L C.P.isLB T.pol.isLB C.P.g T.pol.g
      uC uT HC χC HT χT hAHC hAHT (ψ a) (F a) (hFex a) N (N * (D.EF (H.w0 • (a : D.La)) a).natAbs) hiso wv wv
    have habs : (((D.EF (H.w0 • (a : D.La)) a).natAbs : ℕ) : ℤ) = (ε : ℤ) * D.EF (H.w0 • (a : D.La)) a := by
      by_cases ha : a = 0
      · subst ha
        simp
      · have hne : (a : D.La) ≠ 0 := fun h0 => ha (Subtype.ext h0)
        have hps := hpos (a : D.La) a.2 hne
        rw [Int.natCast_natAbs]
        rcases Int.units_eq_one_or ε with hε | hε <;> rw [hε] at hps ⊢ <;> norm_num at hps ⊢
        · first | exact hps.le | exact abs_of_pos hps | linarith
        · first | exact hps.le | exact abs_of_neg hps | linarith
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have habsC : (((D.EF (H.w0 • (a : D.La)) a).natAbs : ℕ) : ℂ) = ((ε : ℤ) : ℂ) * D.EF (H.w0 • (a : D.La)) a := by
      rw [← Int.cast_natCast (R := ℂ), habs, Int.cast_mul]
    push_cast at hp
    rw [habsC] at hp
    have : (N : ℂ) * (hermForm HT (x a) (x a) - (D.EF (H.w0 • (a : D.La)) a : ℂ) * ((ε : ℤ) * hermForm HC wv wv)) = 0 := by
      simp only [hxdef]
      linear_combination hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hNC)
  have hpol := fun a b => polarise D L HT ω ((ε : ℤ) * hermForm HC wv wv) hω x hxadd hxrt hq a b
  refine ⟨?_, hadd, hlin, ?_⟩
  · intro a
    refine ⟨hmon a, ?_⟩
    intro c
    have e1 : ψ a ≫ (Serre.comapAct T.t.act (algebraMap (OK H) (𝓞 E))).act c = ψ ((c : 𝓞 E) • a) := by
      rw [hlin]
      rfl
    rw [e1]
    apply hFuniq
    intro z
    obtain ⟨s, rfl⟩ := span z
    obtain ⟨G, hGex, hGw⟩ := hG c
    have lhs : F ((c : 𝓞 E) • a) (s • wv) = (s * τ₀ c) • x a := by rw [hFs, hxc, smul_smul]
    have rhs : F a (G (s • wv)) = (s * τ₀ c) • x a := by rw [map_smul, hGw, smul_smul, map_smul]
    rw [lhs, ← Category.assoc, ← hGex, ← hFex a, rhs]
  · intro a b
    obtain ⟨G, hGex, hGw⟩ := hG (h a b)
    have hW := (GlobalTheory.T.weilEq_iff_hermForm_eq_complex hTh hLaws C.P C.P T.pol C.P uC uC uT uC HT HC χT χC hAHT hAHC (ψ a) (ψ b)
      (C.act.act (h a b)) (𝟙 C.P.A) (F a) (F b) G LinearMap.id (hFex a) (hFex b) hGex (fun z => by simp)).mpr ?_
    · exact GlobalTheory.T.lambdaBundleIso_of_weilPairing_compatible hLaws ℂ C.P C.P T.pol C.P (ψ a) (ψ b) (C.act.act (h a b)) (𝟙 C.P.A) (hmon a) (hmon b)
        (C.act.hom _) inferInstance hW
    intro z w
    obtain ⟨s, rfl⟩ := span z
    obtain ⟨t', rfl⟩ := span w
    have e : h a b = (((ε : ℤ) * (D.EF (H.w0 • (a : D.La)) b - D.EF a b) : ℤ) : OK H) +
        (((ε : ℤ) * D.EF a b : ℤ) : OK H) * wK H := by
      apply Subtype.ext
      rw [hK]
      push_cast
      rfl
    have hh : τ₀ (h a b) = (((ε : ℤ) * (D.EF (H.w0 • (a : D.La)) b - D.EF a b) : ℤ) : ℂ) +
        (((ε : ℤ) * D.EF a b : ℤ) : ℂ) * ω := by
      rw [e, map_add, map_mul, map_intCast, map_intCast, hτ₀]
    rw [hFs, hFs, map_smul, hGw, LinearMap.id_apply, smul_smul, GlobalTheory.EigenNorm.hermForm_smul_left,
      GlobalTheory.EigenNorm.hermForm_smul_right, GlobalTheory.EigenNorm.hermForm_smul_left, GlobalTheory.EigenNorm.hermForm_smul_right,
      hpol a b, hh]
    push_cast
    ring
end GlobalTheory.CM.FamPairing
