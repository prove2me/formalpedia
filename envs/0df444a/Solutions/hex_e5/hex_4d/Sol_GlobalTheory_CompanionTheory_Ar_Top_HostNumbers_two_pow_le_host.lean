-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.HostNumbers.two_pow_le_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:15:22.545202+00:00
-- url     : https://prove2.me/submissions/6db24631-ca37-4b22-b523-5944b1b24d31

import Mathlib
import Definitions.hex_98.hex_01.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExists
import Definitions.hex_69.hex_e3.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagBound
import Definitions.hex_c4.hex_d4.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_TrivFlagOnHodge
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_7a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuadraticFieldDiscPrimeThreeModFour
import Definitions.hex_30.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CmHostRankBounds
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.LowerBoundFree (ComponentData ComponentSetting degMu ArLimExists slX)
namespace GlobalTheory.CompanionTheory.Ar.Top.HostNumbers
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
private theorem two_mul_pow_self_le_succ_pow (m : ℕ) (hm : 1 ≤ m) : 2 * m ^ m ≤ (m + 1) ^ m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hb : (1:ℝ) + m * (1 / m) ≤ (1 + 1 / m) ^ m :=
    one_add_mul_le_pow (by have : (0:ℝ) ≤ 1 / m := by positivity
                           linarith) m
  have h1 : (1:ℝ) + m * (1 / m) = 2 := by field_simp; ring
  have hR : (2:ℝ) * (m:ℝ) ^ m ≤ ((m:ℝ) + 1) ^ m := by
    calc (2:ℝ) * (m:ℝ) ^ m = (1 + m * (1 / m)) * (m:ℝ) ^ m := by rw [h1]
      _ ≤ (1 + 1 / m) ^ m * (m:ℝ) ^ m := by gcongr
      _ = ((1 + 1 / m) * m) ^ m := by rw [mul_pow]
      _ = ((m:ℝ) + 1) ^ m := by congr 1; field_simp
  exact_mod_cast hR
private theorem two_pow_mul_factorial_le_two_mul_pow_self (m : ℕ) (hm : 1 ≤ m) : 2 ^ m * m.factorial ≤ 2 * m ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 := two_mul_pow_self_le_succ_pow k hk
    calc 2 ^ (k+1) * (k+1).factorial = 2 * (k+1) * (2 ^ k * k.factorial) := by
          rw [Nat.factorial_succ, pow_succ]; ring
      _ ≤ 2 * (k+1) * (2 * k ^ k) := Nat.mul_le_mul_left _ ih
      _ ≤ 2 * (k+1) * (k+1) ^ k := Nat.mul_le_mul_left _ h1
      _ = 2 * (k+1) ^ (k+1) := by ring
private theorem two_pow_mul_factorial_sq_le_pow_two_mul (m : ℕ) (hm : 2 ≤ m) :
    2 ^ m * m.factorial ^ 2 ≤ m ^ (2 * m) := by
  have h := two_pow_mul_factorial_le_two_mul_pow_self m (by omega)
  have hsq : (2 ^ m * m.factorial) ^ 2 ≤ (2 * m ^ m) ^ 2 := Nat.pow_le_pow_left h 2
  have h4' : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have h4 : 4 * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ h4'
  have h5 : 4 * (2 ^ m * m.factorial ^ 2) ≤ 4 * m ^ (2 * m) := by
    calc 4 * (2 ^ m * m.factorial ^ 2) = (4 * 2 ^ m) * m.factorial ^ 2 := by ring
      _ ≤ (2 ^ m * 2 ^ m) * m.factorial ^ 2 := Nat.mul_le_mul_right _ h4
      _ = (2 ^ m * m.factorial) ^ 2 := by ring
      _ ≤ (2 * m ^ m) ^ 2 := hsq
      _ = 4 * m ^ (2 * m) := by ring
  exact Nat.le_of_mul_le_mul_left h5 (by norm_num)
end GlobalTheory.CompanionTheory.Ar.Top.HostNumbers
end
end

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.LowerBoundFree (ComponentData ComponentSetting degMu ArLimExists slX)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.HostNumbers
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.Ar.Top.HostNumbers
theorem _root_.solution (H : Host E) : 2 ^ Module.finrank ℚ E ≤ (discr E).natAbs := by
  let F := maximalRealSubfield E
  have hdiff : differentIdeal (𝓞 F) (𝓞 E) = ⊤ := by
    letI := FractionRing.liftAlgebra (𝓞 F) (FractionRing (𝓞 E))
    haveI := H.unram
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    haveI := hP.isPrime
    have hdvd : P ∣ differentIdeal (𝓞 F) (𝓞 E) := Ideal.dvd_iff_le.mpr hle
    have hun : Algebra.IsUnramifiedAt (𝓞 F) P :=
      Algebra.FormallyUnramified.comp (𝓞 F) (𝓞 E) (Localization.AtPrime P)
    exact ((not_dvd_differentIdeal_iff (A := 𝓞 F) (P := P)).mpr hun) hdvd
  have h2 : Module.finrank F E = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F E
  have htow : (discr E).natAbs = (discr F).natAbs ^ 2 := by
    rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) E (𝓞 E),
      hdiff, ← Ideal.one_eq_top, map_one, one_mul, h2]
  have hfr : Module.finrank ℚ E = 2 * Module.finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E, h2, mul_comm]
  have hFpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  rcases Nat.lt_or_ge (Module.finrank ℚ F) 2 with hm | hm
  · exfalso
    have hm1 : Module.finrank ℚ F = 1 := by omega
    have hE : 2 < |discr E| := NumberField.abs_discr_gt_two (by rw [hfr]; omega)
    have hinj : Function.Injective (Algebra.ofId ℚ F) := (Algebra.ofId ℚ F).toRingHom.injective
    have hsurj : Function.Surjective (Algebra.ofId ℚ F) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (Algebra.ofId ℚ F).toLinearMap) (by rw [Module.finrank_self, hm1])).mp hinj
    have hF : discr F = 1 := by
      rw [← NumberField.discr_eq_discr_of_algEquiv ℚ (AlgEquiv.ofBijective (Algebra.ofId ℚ F) ⟨hinj, hsurj⟩),
        NumberField.discr_rat]
    rw [hF] at htow
    have h1 : (discr E).natAbs = 1 := by simpa using htow
    rw [Int.abs_eq_natAbs, h1] at hE
    norm_num at hE
  · have hF := NumberField.abs_discr_ge' F
    rw [NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, mul_zero, pow_zero, one_mul] at hF
    have key := two_pow_mul_factorial_sq_le_pow_two_mul _ hm
    have hR : (2:ℝ) ^ Module.finrank ℚ F ≤ (((discr F).natAbs : ℤ) : ℝ) := by
      rw [← Int.abs_eq_natAbs]
      refine le_trans ?_ hF
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast key
    have hN : 2 ^ Module.finrank ℚ F ≤ (discr F).natAbs := by exact_mod_cast hR
    rw [htow, hfr, pow_mul]
    calc (2 ^ 2) ^ Module.finrank ℚ F = (2 ^ Module.finrank ℚ F) ^ 2 := by
          rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (discr F).natAbs ^ 2 := Nat.pow_le_pow_left hN 2
end GlobalTheory.CompanionTheory.Ar.Top.HostNumbers
