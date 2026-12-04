-- Prove2me | solution 1 for GlobalTheory.AbelianPartNorm.mean_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:03:48.287818+00:00
-- url     : https://prove2.me/submissions/76cfa043-edc9-4f0b-97fc-16df754db655

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_49.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaL2OfAnalyticGenerator
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalFormsEqOfKeyDataIsoComplex
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_30.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPullEqOfLbIsoPow
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AbelianPartSectionNormSqEqThetaData
import Theorems.hex_b8.hex_9d.Thm_GlobalTheory_AbelianPartNorm_mem_of_integral
import Theorems.hex_05.hex_a8.Thm_GlobalTheory_AbelianPartNorm_form_eq
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_55.hex_84.Thm_GlobalTheory_AppellHumbertTrivial_re_hermForm_add_self
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_49.hex_69.Thm_GlobalTheory_IsSymplecticBasisOfType_finrank_eq
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_33.hex_9a.Thm_GlobalTheory_ThetaMean_exists_fundamentalDomain_mean_norm_sq_thetaChar
import Theorems.hex_0d.hex_4d.Thm_GlobalTheory_ThetaSquareIntegrable_posDef_form
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries Matrix Topology
open MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open GlobalTheory GlobalTheory.AbelianPartNorm
namespace GlobalTheory.AbelianPartNorm
theorem _root_.solution {n g : ℕ} {τ : Matrix (Fin n) (Fin n) ℂ} {c₁ c₂ : Fin n → ℂ} (hs : τ.IsSymm)
    (hp : (τ.map Complex.im).PosDef) (h₁ : ∀ i, c₁ i = 0 ∨ c₁ i = 1 / 2) (h₂ : ∀ i, c₂ i = 0 ∨ c₂ i = 1 / 2)
    {κ : ℂ} (hκ : κ ≠ 0) {Λ : Submodule ℤ (Fin g → ℂ)} [DiscreteTopology Λ] {Hm : Matrix (Fin g) (Fin g) ℂ}
    (hH : Hm.IsHermitian) (hint : ∀ a b : Λ, ∃ k : ℤ, (k : ℝ) = (hermForm Hm a b).im)
    {χ : Λ → ℂ} (hχ : ∀ l, ‖χ l‖ = 1) {θ : (Fin g → ℂ) → ℂ}
    (hθ : ∀ (l : Λ) z, θ (z + l) = χ l * Complex.exp (Real.pi * hermForm Hm z l + Real.pi / 2 * hermForm Hm l l) * θ z)
    (F : (Fin n → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (hFs : Function.Surjective F)
    (hF : ∀ a b : Fin n → ℤ, F ((fun i => (a i : ℂ)) + τ *ᵥ (fun i => (b i : ℂ))) ∈ Λ)
    {ρ : (Fin n → ℂ) → ℂ} (hρ : Differentiable ℂ ρ) (hρn : ∀ x, ρ x ≠ 0) (hρ0 : ρ 0 = 1)
    (e : ∀ x, κ * thetaChar τ c₁ c₂ x = θ (F x) * ρ x) {Fd : Set (Fin g → ℂ)}
    (hFd : IsAddFundamentalDomain Λ Fd volume) :
    (∫ z in Fd, ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (hermForm Hm z z).re)) / (volume Fd).toReal =
      ‖κ‖ ^ 2 * (Real.sqrt (2 ^ n * (τ.map Complex.im).det))⁻¹ := by
  obtain ⟨k1, k2⟩ := form_eq hs hp h₁ h₂ hκ hH hχ hθ F hF hρ hρn hρ0 e
  have hFi : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra h0
    have h1 := (GlobalTheory.ThetaSquareIntegrable.posDef_form (h := 1) hp (by simp)).2 x h0
    have h2 := k1 x x
    rw [hx] at h2
    simp [hermForm] at h1 h2
    rw [← h2] at h1
    simp at h1
  let Fe := LinearEquiv.ofBijective F ⟨hFi, hFs⟩
  obtain rfl : n = g := by simpa using Fe.finrank_eq
  obtain ⟨h, hh⟩ : ∃ h, h = LinearMap.toMatrix' Fe.symm.toLinearMap := ⟨_, rfl⟩
  have hm : ∀ x, h *ᵥ F x = x := fun x => by
    rw [hh, LinearMap.toMatrix'_mulVec]
    exact Fe.symm_apply_apply x
  have hu : IsUnit h.det := by
    rw [hh, LinearMap.det_toMatrix']
    exact Fe.symm.isUnit_det'
  have hΛ : ∀ lam, lam ∈ Λ.toAddSubgroup ↔ ∃ a b : Fin n → ℤ,
      h *ᵥ lam = (fun i => (a i : ℂ)) + τ *ᵥ (fun i => (b i : ℂ)) := fun lam => by
    obtain ⟨x, rfl⟩ := hFs lam
    rw [hm]
    constructor
    · intro hx
      refine mem_of_integral hs hp x fun a b => ?_
      rw [← k1]
      exact hint ⟨_, hx⟩ ⟨_, hF a b⟩
    · rintro ⟨a, b, rfl⟩
      exact hF a b
  obtain ⟨Fd', hFd', hI⟩ := GlobalTheory.ThetaMean.exists_fundamentalDomain_mean_norm_sq_thetaChar n τ h c₁ c₂ _ hs hp hu h₁ h₂ hΛ
  replace hFd : IsAddFundamentalDomain Λ.toAddSubgroup Fd volume := hFd
  have hcount : Countable Λ.toAddSubgroup := countable_of_Lindelof_of_discrete (X := Λ)
  have hinv : ∀ (l : Λ.toAddSubgroup) (z : Fin n → ℂ), ‖θ (l +ᵥ z)‖ ^ 2 * Real.exp (-Real.pi * (hermForm Hm (l +ᵥ z) (l +ᵥ z)).re) =
      ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (hermForm Hm z z).re) := fun l z => by
    have : l +ᵥ z = z + (⟨l.1, l.2⟩ : Λ) := add_comm _ _
    rw [this, hθ, AppellHumbertTrivial.re_hermForm_add_self hH, norm_mul, norm_mul, hχ, Complex.norm_exp, _root_.one_mul, mul_pow, ← Real.exp_nat_mul,
      mul_comm (Real.exp _), _root_.mul_assoc, ← Real.exp_add]
    congr 2
    simp
    ring
  have hvol : (volume Fd).toReal = (volume Fd').toReal := by
    simpa [Measure.real] using hFd.setIntegral_eq hFd' (f := fun _ => (1 : ℝ)) fun _ _ => rfl
  rw [hFd.setIntegral_eq hFd' hinv, hvol, ← hI, ← mul_div_assoc, ← MeasureTheory.integral_const_mul]
  congr 2
  funext z
  obtain ⟨x, rfl⟩ := hFs z
  rw [k2, hm]
end GlobalTheory.AbelianPartNorm
