-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.addVal_le_vAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:59:51.743351+00:00
-- url     : https://prove2.me/submissions/7ce7a770-84e3-4f01-896e-7d1c47f491e9

import Definitions.hex_d5.hex_2a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SectionMonomialGenerators
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Theorems.hex_12.hex_99.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_jF_C
import Theorems.hex_df.hex_54.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_jK_map
import Theorems.hex_16.hex_c9.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_val_algebraMap
import Theorems.hex_a8.hex_7d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_val_le_one_of_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_92.hex_a5.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Op_irreducible_map
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (p : MvPolynomial (Idx D j N) B.KO) (β : Idx D j N →₀ ℕ) (r : Op X la N) (hβ : p.coeff β ≠ 0)
    (hr : algebraMap (Op X la N) (Kp X la N) r = jF X la N p) :
    IsDiscreteValuationRing.addVal (Op X la N) r ≤ ((vAdd la (p.coeff β)).toNat : ℕ∞) := by
  classical

  obtain ⟨β0, hβ0, hmax⟩ := Finset.exists_max_image p.support (fun γ => la.valuation B.KO (p.coeff γ))
    ⟨β, MvPolynomial.mem_support_iff.mpr hβ⟩
  have hc0 : p.coeff β0 ≠ 0 := MvPolynomial.mem_support_iff.mp hβ0
  set c0 : B.KO := p.coeff β0 with hc0def
  have hle : ∀ γ, la.valuation B.KO (p.coeff γ) ≤ la.valuation B.KO c0 := by
    intro γ
    by_cases hγ : γ ∈ p.support
    · exact hmax γ hγ
    · rw [MvPolynomial.notMem_support_iff.mp hγ, map_zero]; exact zero_le

  have hq : MvPolynomial.map (algebraMap B.KO (X.Kl la)) (MvPolynomial.C c0⁻¹ * p) ∈
      Set.range (MvPolynomial.map (σ := Idx D j N) (algebraMap (X.Ol la) (X.Kl la))) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨γ, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hy
    have hm : algebraMap B.KO (X.Kl la) (c0⁻¹ * p.coeff γ) ∈ la.adicCompletionIntegers B.KO := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, val_algebraMap, map_mul, map_inv₀]
      exact (inv_mul_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc0))).mpr (hle γ)
    exact ⟨⟨_, hm⟩, by rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]; rfl⟩
  obtain ⟨q, hq⟩ := hq
  have hq1 : q.coeff β0 = 1 := by
    apply IsFractionRing.injective (X.Ol la) (X.Kl la)
    rw [← MvPolynomial.coeff_map, hq, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, ← hc0def, inv_mul_cancel₀ hc0,
      map_one, map_one]
  have hqu : IsUnit (algebraMap (Pol X la N) (Op X la N) q) := by
    rw [IsLocalization.AtPrime.isUnit_to_map_iff (Op X la N) (gI X la N)]
    intro hmem
    have := (MvPolynomial.mem_map_C_iff (I := IsLocalRing.maximalIdeal (X.Ol la))).mp hmem β0
    rw [hq1] at this
    exact (Ideal.ne_top_iff_one _).mp (IsLocalRing.maximalIdeal.isMaximal _).ne_top this
  obtain ⟨uq, huq⟩ := hqu
  have hfac : jF X la N p = algebraMap (X.Kl la) (Kp X la N) (algebraMap B.KO (X.Kl la) c0) *
      algebraMap (Op X la N) (Kp X la N) (uq : Op X la N) := by
    rw [huq, ← jK_map, hq, ← jF_C]
    show _ = jF X la N (MvPolynomial.C c0) * jF X la N (MvPolynomial.C c0⁻¹ * p)
    rw [← map_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]

  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.Ol la)
  have hϖ' := Op.irreducible_map X la N hϖ
  set n : ℕ := (vAdd la (p.coeff β)).toNat with hn
  by_contra hlt
  rw [not_le] at hlt
  have hdvd : algebraMap (X.Ol la) (Op X la N) ϖ ^ (n + 1) ∣ r := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, IsDiscreteValuationRing.addVal_pow,
      IsDiscreteValuationRing.addVal_uniformizer hϖ', nsmul_one]
    exact Order.add_one_le_of_lt hlt
  obtain ⟨s, hs⟩ := hdvd
  have hϖ0 : (ϖ : X.Kl la) ≠ 0 := by
    intro h; exact hϖ.ne_zero (Subtype.ext h)
  have hmem : algebraMap (X.Kl la) (Kp X la N) (algebraMap B.KO (X.Kl la) c0 * ((ϖ : X.Kl la) ^ (n + 1))⁻¹) ∈
      Set.range (algebraMap (Op X la N) (Kp X la N)) := by
    refine ⟨s * ((uq⁻¹ : (Op X la N)ˣ) : Op X la N), ?_⟩
    have hϖK : algebraMap (X.Kl la) (Kp X la N) (ϖ : X.Kl la) =
        algebraMap (Op X la N) (Kp X la N) (algebraMap (X.Ol la) (Op X la N) ϖ) := by
      rw [← IsScalarTower.algebraMap_apply (X.Ol la) (Op X la N) (Kp X la N),
        IsScalarTower.algebraMap_apply (X.Ol la) (X.Kl la) (Kp X la N)]
      rfl
    have hne : algebraMap (X.Kl la) (Kp X la N) (ϖ : X.Kl la) ≠ 0 := (map_ne_zero _).mpr hϖ0
    have h1 : algebraMap (Op X la N) (Kp X la N) (uq : Op X la N) *
        algebraMap (Op X la N) (Kp X la N) ((uq⁻¹ : (Op X la N)ˣ) : Op X la N) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h2 := hr.symm.trans (congrArg (algebraMap (Op X la N) (Kp X la N)) hs)
    rw [hfac, map_mul (algebraMap (Op X la N) (Kp X la N)), map_pow, ← hϖK] at h2
    rw [map_mul (algebraMap (X.Kl la) (Kp X la N)), map_inv₀, map_pow, map_mul (algebraMap (Op X la N) (Kp X la N))]
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hne)]
    calc _ = (algebraMap (X.Kl la) (Kp X la N) (ϖ : X.Kl la) ^ (n + 1) * algebraMap (Op X la N) (Kp X la N) s) *
          algebraMap (Op X la N) (Kp X la N) ((uq⁻¹ : (Op X la N)ˣ) : Op X la N) := by ring
      _ = _ := by rw [← h2, mul_assoc, h1, mul_one]
  have hv := val_le_one_of_mem X la N hmem
  rw [map_mul, map_inv₀, map_pow, val_algebraMap] at hv
  have hvϖ0 : Valued.v (ϖ : X.Kl la) ≠ 0 := (Valuation.ne_zero_iff _).mpr hϖ0
  have hvϖ : Valued.v (ϖ : X.Kl la) < 1 := by
    refine lt_of_le_of_ne ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp ϖ.2) fun h => ?_
    exact hϖ.not_isUnit ((Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.valuationSubring.integers (Valued.v : Valuation (X.Kl la) _))).mpr h)
  have hv2 : la.valuation B.KO c0 ≤ Valued.v (ϖ : X.Kl la) ^ (n + 1) :=
    by simpa using (mul_inv_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hvϖ0))).mp hv
  have hvβ0 : la.valuation B.KO (p.coeff β) ≠ 0 := (Valuation.ne_zero_iff _).mpr hβ
  have h3 : WithZero.log (la.valuation B.KO (p.coeff β)) ≤ WithZero.log (Valued.v (ϖ : X.Kl la) ^ (n + 1)) :=
    (WithZero.log_le_log hvβ0 (pow_ne_zero _ hvϖ0)).mpr ((hle β).trans hv2)
  have h4 : WithZero.log (Valued.v (ϖ : X.Kl la)) < 0 := by
    rw [← WithZero.log_one, WithZero.log_lt_log hvϖ0 one_ne_zero]; exact hvϖ
  rw [WithZero.log_pow] at h3
  have h5 : vAdd la (p.coeff β) ≤ n := by rw [hn]; exact Int.self_le_toNat _
  unfold vAdd at h5
  have h6 : ((n + 1 : ℕ) : ℤ) * WithZero.log (Valued.v (ϖ : X.Kl la)) ≤ ((n + 1 : ℕ) : ℤ) * (-1) :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  rw [nsmul_eq_mul] at h3
  push_cast at h3 h6
  linarith
end Formalism.MainNotions.Gaps.EtaleWeightGaps
