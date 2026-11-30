-- Prove2me | solution 1 for Formalism.L2.Pj.GenericSectionMinimum.isIntegral_xr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:09:11.249382+00:00
-- url     : https://prove2.me/submissions/ab122916-99c9-4c1c-a7be-3adcfba8c3bb

import Definitions.hex_b5.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_SumT0MulRatioEqOne
import Definitions.hex_f0.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_TotalDegreePderivLt
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_0d.hex_d3.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenericSectionMinimumIntegral
import Theorems.hex_72.hex_4c.Thm_Formalism_L2_Pj_GenericSectionMinimum_isIntegral_of_quot
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_9d.hex_fc.Thm_Formalism_L2_Pj_GenericSectionMinimum_IsDer_mem_max
import Theorems.hex_20.hex_a9.Thm_Formalism_L2_Pj_GenericSectionMinimum_IsDer_quot
import Theorems.hex_2c.hex_c6.Thm_Formalism_L2_Pj_GenericSectionMinimum_dF_algebraMap
import Theorems.hex_cd.hex_6a.Thm_Formalism_L2_Pj_GenericSectionMinimum_dF_xr
import Theorems.hex_22.hex_50.Thm_Formalism_L2_Pj_GenericSectionMinimum_exists_derOsK
import Theorems.hex_3b.hex_f2.Thm_Formalism_L2_Pj_GenericSectionMinimum_gauss_direct
import Theorems.hex_5a.hex_f9.Thm_Formalism_L2_Pj_GenericSectionMinimum_sum_T0_mul_ratio_eq_one
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_92.hex_a5.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Op_irreducible_map
import Theorems.hex_ea.hex_f7.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isUnif_of_field
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.GenericSectionMinimum
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain IsLocalRing
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace Formalism.L2.Pj.GenericSectionMinimum
theorem _root_.solution (hfd : FiniteDimensional (Kp X la N) (OsK X la w)) (k : Fin N) :
    IsIntegral (Op X la N) (toOsK X la w (xr X la w k)) := by
  classical
  haveI := hfd
  haveI : CharZero (X.Kl la) := charZero_of_injective_algebraMap (algebraMap B.KO (X.Kl la)).injective
  haveI : CharZero (Kp X la N) := charZero_of_injective_algebraMap (algebraMap (X.Kl la) (Kp X la N)).injective
  haveI : IsArtinianRing (OsK X la w) := IsArtinianRing.of_finite (Kp X la N) (OsK X la w)
  have hirr : Irreducible (unif X la) := Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible (X.Ol la))
  have hirrO : Irreducible (unifO X la N) := Op.irreducible_map X la N hirr
  haveI : Algebra.IsIntegral (Kp X la N) (OsK X la w) := Algebra.IsIntegral.of_finite _ _
  have hunif : IsUnif (OsK X la w) (unifO X la N) := isUnif_of_field (Kp X la N) hirrO
  have hu : ∀ n : ℕ, 0 < n → IsUnit (n : OsK X la w) := fun n hn => by
    rw [← map_natCast (algebraMap (Kp X la N) (OsK X la w)) n]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 hn.ne')).map _

  have hδO : ∀ l : Fin N, ∃ δ : OsK X la w → OsK X la w, IsDer δ ∧
      ∀ x, δ (toOsK X la w x) = toOsK X la w (dF X la w l x) := fun l => exists_derOsK X la w l
  choose δO hδOd hδOv using hδO
  refine isIntegral_of_quot _ fun m hm => ?_
  haveI : m.IsMaximal := hm
  letI : Field (OsK X la w ⧸ m) := Ideal.Quotient.field m
  let π : OsK X la w →+* OsK X la w ⧸ m := Ideal.Quotient.mk m

  have hδm : ∀ l : Fin N, ∃ δ : OsK X la w ⧸ m → OsK X la w ⧸ m, IsDer δ ∧ ∀ x, δ (π x) = π (δO l x) :=
    fun l => (hδOd l).quot m (fun x hx => (hδOd l).mem_max hu m hx)
  choose δ hδ hδv using hδm
  by_contra hni

  obtain ⟨V, hRV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure (Op X la N) (OsK X la w ⧸ m)).toSubring) (x := π (toOsK X la w (xr X la w k))) (fun h => hni h)
  have hIV : ∀ z : OsK X la w ⧸ m, IsIntegral (Op X la N) z → z ∈ V := fun z hz => hRV hz
  have hOV : ∀ o : Op X la N, algebraMap (Op X la N) (OsK X la w ⧸ m) o ∈ V := fun o => hIV _ isIntegral_algebraMap
  have hOle : ∀ o : Op X la N, V.valuation (algebraMap (Op X la N) (OsK X la w ⧸ m) o) ≤ 1 := fun o =>
    (V.valuation_le_one_iff _).2 (hOV o)

  have hϖ : V.valuation (algebraMap (Op X la N) (OsK X la w ⧸ m) (unifO X la N)) < 1 := by
    refine lt_of_le_of_ne (hOle _) fun h1 => hxV ?_
    obtain ⟨n, hn⟩ := hunif.denom (toOsK X la w (xr X la w k))
    have hint : IsIntegral (Op X la N) (π (unifO X la N ^ n • toOsK X la w (xr X la w k))) :=
      (show IsIntegral (Op X la N) (unifO X la N ^ n • toOsK X la w (xr X la w k)) from hn).map
        (Ideal.Quotient.mkₐ (Op X la N) m)
    have hmem := hIV _ hint
    rw [Algebra.smul_def, map_mul] at hmem
    rw [← V.valuation_le_one_iff] at hmem ⊢
    have e : π (algebraMap (Op X la N) (OsK X la w) (unifO X la N ^ n)) =
        algebraMap (Op X la N) (OsK X la w ⧸ m) (unifO X la N) ^ n := by
      rw [map_pow, map_pow]; rfl
    rwa [e, Valuation.map_mul, Valuation.map_pow, h1, one_pow, one_mul] at hmem
  have hmax : ∀ a ∈ maximalIdeal (Op X la N), V.valuation (algebraMap (Op X la N) (OsK X la w ⧸ m) a) < 1 := by
    intro a ha
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 hirrO, Ideal.mem_span_singleton'] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [map_mul, Valuation.map_mul]
    calc V.valuation (algebraMap (Op X la N) (OsK X la w ⧸ m) b) *
          V.valuation (algebraMap (Op X la N) (OsK X la w ⧸ m) (unifO X la N))
        ≤ 1 * V.valuation (algebraMap (Op X la N) (OsK X la w ⧸ m) (unifO X la N)) := by gcongr; exact hOle b
      _ < 1 := by rw [one_mul]; exact hϖ
  have hunitV : ∀ u : Op X la N, IsUnit u → V.valuation (algebraMap (Op X la N) (OsK X la w ⧸ m) u) = 1 := by
    intro u hu'
    obtain ⟨u', hu''⟩ := hu'.exists_right_inv
    have e := congrArg (fun z => V.valuation (algebraMap (Op X la N) (OsK X la w ⧸ m) z)) hu''
    simp only [map_mul, Valuation.map_mul, map_one, Valuation.map_one] at e
    refine le_antisymm (hOle u) ?_
    calc (1 : _) = V.valuation (algebraMap (Op X la N) (OsK X la w ⧸ m) u) *
          V.valuation (algebraMap (Op X la N) (OsK X la w ⧸ m) u') := e.symm
      _ ≤ V.valuation (algebraMap (Op X la N) (OsK X la w ⧸ m) u) * 1 := by gcongr; exact hOle u'
      _ = _ := mul_one _

  letI : Algebra (X.Kl la) (OsK X la w ⧸ m) :=
    ((algebraMap (Kp X la N) (OsK X la w ⧸ m)).comp (algebraMap (X.Kl la) (Kp X la N))).toAlgebra
  let T : Fin (WeightFamilies.dimY D j + 1) × Fin N → OsK X la w ⧸ m := fun q =>
    algebraMap (Kp X la N) (OsK X la w ⧸ m) (algebraMap (Op X la N) (Kp X la N) (Tv X la N q))
  let y : Fin N → OsK X la w ⧸ m := fun k => π (toOsK X la w (xr X la w k))
  have hKF : ∀ z : Kp X la N, algebraMap (Kp X la N) (OsK X la w ⧸ m) z =
      π (toOsK X la w (algebraMap (Kp X la N) (Frac0 X la w) z)) := fun z => rfl
  have hδK : ∀ l (z : Kp X la N), δ l (algebraMap (Kp X la N) (OsK X la w ⧸ m) z) =
      algebraMap (Kp X la N) (OsK X la w ⧸ m) (dK X la N (0, l) z) := by
    intro l z
    rw [hKF, hδv, hδOv, dF_algebraMap, ← hKF]
  have hev : ∀ Pp : MvPolynomial (Fin (WeightFamilies.dimY D j + 1) × Fin N) (X.Ol la),
      MvPolynomial.aeval T (MvPolynomial.map (algebraMap (X.Ol la) (X.Kl la)) Pp) =
        algebraMap (Op X la N) (OsK X la w ⧸ m) (algebraMap (Pol X la N) (Op X la N) Pp) := by
    intro Pp
    induction Pp using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C]
      show algebraMap (Kp X la N) (OsK X la w ⧸ m) (algebraMap (X.Kl la) (Kp X la N) (algebraMap (X.Ol la) (X.Kl la) a)) =
        algebraMap (Kp X la N) (OsK X la w ⧸ m) (algebraMap (Op X la N) (Kp X la N)
          (algebraMap (Pol X la N) (Op X la N) (MvPolynomial.C a)))
      rw [← IsScalarTower.algebraMap_apply (X.Ol la) (X.Kl la) (Kp X la N), ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply (X.Ol la) (Pol X la N) (Op X la N),
        ← IsScalarTower.algebraMap_apply (X.Ol la) (Op X la N) (Kp X la N)]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p q hp =>
      simp only [map_mul, hp, MvPolynomial.map_X, MvPolynomial.aeval_X]
      rfl
  have htow : ∀ a : X.Ol la, algebraMap (X.Kl la) (OsK X la w ⧸ m) (algebraMap (X.Ol la) (X.Kl la) a) =
      algebraMap (Op X la N) (OsK X la w ⧸ m) (algebraMap (X.Ol la) (Op X la N) a) := by
    intro a
    show algebraMap (Kp X la N) (OsK X la w ⧸ m) (algebraMap (X.Kl la) (Kp X la N) (algebraMap (X.Ol la) (X.Kl la) a)) =
      algebraMap (Kp X la N) (OsK X la w ⧸ m) (algebraMap (Op X la N) (Kp X la N) (algebraMap (X.Ol la) (Op X la N) a))
    rw [← IsScalarTower.algebraMap_apply (X.Ol la) (X.Kl la) (Kp X la N),
      ← IsScalarTower.algebraMap_apply (X.Ol la) (Op X la N) (Kp X la N)]
  have hmaxOl : ∀ a : X.Ol la, a ∈ maximalIdeal (X.Ol la) →
      V.valuation (algebraMap (X.Kl la) (OsK X la w ⧸ m) (algebraMap (X.Ol la) (X.Kl la) a)) < 1 := by
    intro a ha
    rw [htow]
    refine hmax _ ((mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 ha (isUnit_of_map_unit _ _ hu))
  have hKlO : ∀ c : X.Kl la, V.valuation (algebraMap (X.Kl la) (OsK X la w ⧸ m) c) ≤ 1 →
      c ∈ Set.range (algebraMap (X.Ol la) (X.Kl la)) := by
    intro c hc
    by_cases hc0 : c = 0
    · exact ⟨0, by rw [hc0, map_zero]⟩
    rcases (X.Ol la).mem_or_inv_mem c with hcO | hcO
    · exact ⟨⟨c, hcO⟩, rfl⟩
    · by_cases hu : IsUnit (⟨c⁻¹, hcO⟩ : X.Ol la)
      · obtain ⟨v', hv'⟩ := hu.exists_right_inv
        have e : (c⁻¹ : X.Kl la) * (v' : X.Kl la) = 1 := by
          have := congrArg (fun z : X.Ol la => (z : X.Kl la)) hv'
          simpa using this
        refine ⟨v', ?_⟩
        show (v' : X.Kl la) = c
        calc (v' : X.Kl la) = c * (c⁻¹ * v') := by rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
          _ = c := by rw [e, mul_one]
      · exfalso
        have hlt := hmaxOl ⟨c⁻¹, hcO⟩ ((mem_maximalIdeal _).2 hu)
        have e : V.valuation (algebraMap (X.Kl la) (OsK X la w ⧸ m) c) *
            V.valuation (algebraMap (X.Kl la) (OsK X la w ⧸ m) (algebraMap (X.Ol la) (X.Kl la) ⟨c⁻¹, hcO⟩)) = 1 := by
          rw [← Valuation.map_mul, ← map_mul]
          show V.valuation (algebraMap (X.Kl la) (OsK X la w ⧸ m) (c * c⁻¹)) = 1
          rw [mul_inv_cancel₀ hc0, map_one, Valuation.map_one]
        have hlt2 : V.valuation (algebraMap (X.Kl la) (OsK X la w ⧸ m) c) *
            V.valuation (algebraMap (X.Kl la) (OsK X la w ⧸ m) (algebraMap (X.Ol la) (X.Kl la) ⟨c⁻¹, hcO⟩)) < 1 := by
          calc V.valuation (algebraMap (X.Kl la) (OsK X la w ⧸ m) c) *
              V.valuation (algebraMap (X.Kl la) (OsK X la w ⧸ m) (algebraMap (X.Ol la) (X.Kl la) ⟨c⁻¹, hcO⟩))
              ≤ 1 * V.valuation (algebraMap (X.Kl la) (OsK X la w ⧸ m) (algebraMap (X.Ol la) (X.Kl la) ⟨c⁻¹, hcO⟩)) := by
                gcongr
            _ < 1 := by rw [one_mul]; exact hlt
        exact absurd e (ne_of_lt hlt2)
  have hG : ∀ Q : MvPolynomial (Fin (WeightFamilies.dimY D j + 1) × Fin N) (X.Kl la),
      (∀ α, V.valuation (algebraMap (X.Kl la) (OsK X la w ⧸ m) (Q.coeff α)) ≤ 1) →
      (∃ α, V.valuation (algebraMap (X.Kl la) (OsK X la w ⧸ m) (Q.coeff α)) = 1) →
      V.valuation (MvPolynomial.aeval T Q) = 1 := by
    rintro Q hle ⟨α, hα⟩
    obtain ⟨Pp, rfl⟩ : Q ∈ Set.range (MvPolynomial.map (algebraMap (X.Ol la) (X.Kl la))) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro c hc
      obtain ⟨β, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
      exact hKlO _ (hle β)
    rw [hev]
    apply hunitV
    rw [IsLocalization.AtPrime.isUnit_to_map_iff (Op X la N) (gI X la N)]
    show Pp ∉ gI X la N
    intro hg
    rw [gI, Formalism.DV.gaussIdeal, MvPolynomial.mem_map_C_iff] at hg
    rw [MvPolynomial.coeff_map] at hα
    exact (hmaxOl _ (hg α)).ne hα
  have hδ0 : ∀ l k, δ l (T (0, k)) = if k = l then 1 else 0 := by
    intro l k
    show δ l (algebraMap (Kp X la N) (OsK X la w ⧸ m) (algebraMap (Op X la N) (Kp X la N) (Tv X la N (0, k)))) = _
    rw [hδK, dK_Tv]
    by_cases hk : k = l
    · subst hk; simp
    · rw [if_neg (fun h => hk (Prod.mk.inj h).2), if_neg hk, map_zero]
  have hδs : ∀ l (i : Fin (WeightFamilies.dimY D j)) k, δ l (T (i.succ, k)) = 0 := by
    intro l i k
    show δ l (algebraMap (Kp X la N) (OsK X la w ⧸ m) (algebraMap (Op X la N) (Kp X la N) (Tv X la N (i.succ, k)))) = 0
    rw [hδK, dK_Tv, if_neg (fun h => Fin.succ_ne_zero i (Prod.mk.inj h).1), map_zero]
  have hδKl : ∀ l (c : X.Kl la), δ l (algebraMap (X.Kl la) (OsK X la w ⧸ m) c) = 0 := by
    intro l c
    show δ l (algebraMap (Kp X la N) (OsK X la w ⧸ m) (algebraMap (X.Kl la) (Kp X la N) c)) = 0
    rw [hδK, dK_Kl, map_zero]
  have hδy : ∀ l k, δ l (y k) = -(y k * y l) := by
    intro l k
    show δ l (π (toOsK X la w (xr X la w k))) = _
    rw [hδv, hδOv, dF_xr, map_neg, map_mul, map_neg, map_mul]
  have h1 : ∑ k, T (0, k) * y k = 1 := by
    have := congrArg (fun z => π (toOsK X la w z)) (sum_T0_mul_ratio_eq_one X la w)
    simp only [map_sum, map_mul, map_one] at this
    exact this
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (X.Kl la) (Set.range T)) (OsK X la w ⧸ m) := by
    set Sa := Algebra.adjoin (X.Kl la) (Set.range T) with hSa
    have hmemS : ∀ Q : MvPolynomial (Fin (WeightFamilies.dimY D j + 1) × Fin N) (X.Kl la), MvPolynomial.aeval T Q ∈ Sa := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.aeval_C]; exact Sa.algebraMap_mem c
      | add p q hp hq => rw [map_add]; exact Sa.add_mem hp hq
      | mul_X p q hp => rw [map_mul, MvPolynomial.aeval_X]; exact Sa.mul_mem hp (Algebra.subset_adjoin ⟨q, rfl⟩)
    letI : Algebra (Pol X la N) (OsK X la w ⧸ m) :=
      ((algebraMap (Op X la N) (OsK X la w ⧸ m)).comp (algebraMap (Pol X la N) (Op X la N))).toAlgebra
    haveI : IsScalarTower (Pol X la N) (Op X la N) (OsK X la w ⧸ m) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hPS : ∀ Pp : Pol X la N, algebraMap (Pol X la N) (OsK X la w ⧸ m) Pp ∈ Sa := fun Pp => by
      show algebraMap (Op X la N) (OsK X la w ⧸ m) (algebraMap (Pol X la N) (Op X la N) Pp) ∈ Sa
      rw [← hev]
      exact hmemS _
    have hinj : Function.Injective (algebraMap (Pol X la N) (OsK X la w ⧸ m)) := by
      show Function.Injective ((algebraMap (Kp X la N) (OsK X la w ⧸ m)).comp
        ((algebraMap (Op X la N) (Kp X la N)).comp (algebraMap (Pol X la N) (Op X la N))))
      exact (algebraMap (Kp X la N) _).injective.comp ((IsFractionRing.injective _ _).comp
        (IsLocalization.injective (Op X la N) (gI X la N).primeCompl_le_nonZeroDivisors))
    let ψ : Pol X la N →+* Sa := (algebraMap (Pol X la N) (OsK X la w ⧸ m)).codRestrict Sa hPS
    haveI : Algebra.IsIntegral (Kp X la N) (OsK X la w ⧸ m) := Algebra.IsIntegral.of_finite _ _
    refine ⟨fun f => ?_⟩
    have hfK : IsAlgebraic (Kp X la N) f := (Algebra.IsIntegral.isIntegral f).isAlgebraic
    have hfO : IsAlgebraic (Op X la N) f :=
      (IsFractionRing.isAlgebraic_iff (A := Op X la N) (K := Kp X la N) (C := OsK X la w ⧸ m)).2 hfK
    obtain ⟨p, hp0, hp⟩ := hfO
    obtain ⟨⟨b, hb⟩, hbp⟩ := IsLocalization.integerNormalization_map_to_map (gI X la N).primeCompl p
    have hp'0 : IsLocalization.integerNormalization (gI X la N).primeCompl p ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hbp
      have hb' : algebraMap (Pol X la N) (Op X la N) b ≠ 0 :=
        (IsLocalization.map_units (Op X la N) (⟨b, hb⟩ : (gI X la N).primeCompl)).ne_zero
      rw [← algebraMap_smul (Op X la N) b p] at hbp
      exact hp0 ((smul_eq_zero.mp hbp.symm).resolve_left hb')
    refine ⟨(IsLocalization.integerNormalization (gI X la N).primeCompl p).map ψ,
      (Polynomial.map_ne_zero_iff (fun a b' hab => hinj (congrArg Subtype.val hab))).2 hp'0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e : (algebraMap Sa (OsK X la w ⧸ m)).comp ψ = algebraMap (Pol X la N) (OsK X la w ⧸ m) :=
      RingHom.ext fun _ => rfl
    rw [e, ← Polynomial.aeval_def]
    exact IsLocalization.integerNormalization_aeval_eq_zero (M := (gI X la N).primeCompl) p hp
  exact hxV (gauss_direct (WeightFamilies.dimY D j) N T y δ hδ hδKl hδ0 hδs hδy h1 halg V hG k)
end Formalism.L2.Pj.GenericSectionMinimum
