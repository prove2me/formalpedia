-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.first_psi_bound_of_zero_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:49:41.579075+00:00
-- url     : https://prove2.me/submissions/9d9a0d24-a54c-42a3-9a89-71244b0f3799

import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_44.hex_be.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealIntegralFormula
import Definitions.hex_bb.hex_91.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpNegLeDivPowFour
import Definitions.hex_0a.hex_c9.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimesInProgressionCountLowerBound
import Definitions.hex_a4.hex_5c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmallPrimeFactorSumBound
import Definitions.hex_ae.hex_d4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealHasDerivBound
import Definitions.hex_7d.hex_bf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PsiZeroIntegral
import Definitions.hex_d5.hex_dc.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HasDerivAtLogSquareAntiderivative
import Definitions.hex_08.hex_b4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ShortIntervalImpliesProgressionsStatement
import Definitions.hex_6a.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CharacterEstimateOfHypothesis
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_cc.hex_9d.Def_Formalism_ZetaNonvanishing_GzLipschitz
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Filter Topology
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution {C C2 : ℝ} (hC : 0 < C) (hC2 : 0 ≤ C2) (D : D7) (h7 : adm7 D C) (hZ : ZeroSum C2) :
    FirstPsiBound (C * (5 + C2) + C2) := by
  intro Q hQ N _ χ hχ hg u hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hN1 : N ≠ 1 := by
    intro h
    subst h
    exact hχ (DirichletCharacter.level_one χ)
  have hN2 : 2 ≤ N := by
    have := NeZero.ne N
    omega
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNQ : (N : ℝ) ≤ Q := hg.2.2.1
  have hQ2 : 2 ≤ Q := hN2'.trans hNQ
  set P : ℝ := u ^ (1 - (1 : ℝ) / 400) with hP
  set L : ℝ := Real.log (u * Q) with hL
  have hP1 : 1 ≤ P := Real.one_le_rpow hu1 (by norm_num)
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    nlinarith
  obtain ⟨T, hT2, hTu, hTQ, hTdiv⟩ : ∃ T : ℝ, 2 ≤ T ∧ T ≤ u ∧ T ≤ Q ∧ u / T ≤ P + u / Q := by
    rcases le_total u Q with h | h
    · refine ⟨u, hu, le_rfl, h, ?_⟩
      rw [div_self hu0.ne']
      have : 0 ≤ u / Q := by positivity
      linarith
    · refine ⟨Q, hQ2, h, le_rfl, ?_⟩
      linarith
  have hT0 : 0 < T := by linarith
  obtain ⟨hfin, hexp⟩ := h7 N χ hg.1 u T hT2 hTu

  have hN0 : (0 : ℝ) < N := by linarith
  have l1 : 0 ≤ Real.log (N * u * T) := by
    apply Real.log_nonneg
    have : 1 ≤ (N : ℝ) * u := by nlinarith
    nlinarith
  have l2 : Real.log (N * u * T) ≤ 2 * L := by
    have s1 : (N : ℝ) * u * T ≤ Q * u * u := by gcongr
    have s2 : Q * u * u ≤ (u * Q) ^ 2 := by
      calc Q * u * u = Q * u * u * 1 := by ring
        _ ≤ Q * u * u * Q := by gcongr; linarith
        _ = (u * Q) ^ 2 := by ring
    have := Real.log_le_log (by positivity) (s1.trans s2)
    rw [Real.log_pow] at this
    simpa [hL] using this
  have l3 : Real.log (N * u) ≤ L := by
    apply Real.log_le_log (by positivity)
    rw [mul_comm]
    gcongr
  have l4 : 0 ≤ Real.log (Q * 1) := Real.log_nonneg (by linarith)
  have l5 : Real.log (Q * 1) ≤ L := by
    apply Real.log_le_log (by positivity)
    nlinarith
  have l6 : 0 ≤ Real.log (Q * T) := Real.log_nonneg (by nlinarith)
  have l7 : Real.log (Q * T) ≤ L := by
    apply Real.log_le_log (by positivity)
    rw [mul_comm u Q]
    gcongr
  have q1 : Real.log (N * u * T) ^ 2 ≤ 4 * L ^ 2 := by
    have := pow_le_pow_left₀ l1 l2 2
    nlinarith
  have q2 : Real.log (Q * 1) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ l4 l5 2
  have q3 : Real.log (Q * T) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ l6 l7 2
  have hL2 : 0 ≤ L ^ 2 := by positivity
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hLP : L ^ 2 ≤ L ^ 2 * P := by nlinarith
  have hUQ : 0 ≤ u / Q := by positivity

  have e1 : u * Real.log (N * u * T) ^ 2 / T ≤ 4 * L ^ 2 * (P + u / Q) := by
    calc u * Real.log (N * u * T) ^ 2 / T = u / T * Real.log (N * u * T) ^ 2 := by ring
      _ ≤ (P + u / Q) * (4 * L ^ 2) :=
          mul_le_mul hTdiv q1 (by positivity) (by linarith)
      _ = 4 * L ^ 2 * (P + u / Q) := by ring
  have e2 : Real.log (N * u) ≤ L ^ 2 * P := l3.trans (hLL.trans hLP)
  have e3 : ∑ᶠ ρ ∈ ZerosBelow χ 1, (zOrd χ ρ : ℝ) / ‖ρ‖ ≤ C2 * L ^ 2 * P := by
    refine (hZ Q N χ hχ hg 1 le_rfl).trans ?_
    calc C2 * Real.log (Q * 1) ^ 2 ≤ C2 * (L ^ 2 * P) :=
          mul_le_mul_of_nonneg_left (q2.trans hLP) hC2
      _ = C2 * L ^ 2 * P := by ring

  have hterm : ∀ ρ ∈ hfin.toFinset,
      ‖(zOrd χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖ ≤ P * ((zOrd χ ρ : ℝ) / ‖ρ‖) := by
    intro ρ hρ
    obtain ⟨r0, r1, r2, r3⟩ : ρ ∈ ZerosBelow χ T := hfin.mem_toFinset.mp hρ
    have hre : ρ.re ≤ 1 - 1 / 400 := by
      by_contra hh
      push Not at hh
      exact hg.2.2.2 ρ hh (r2.le.trans hTQ) r3
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    have hle : u ^ ρ.re ≤ P := Real.rpow_le_rpow_of_exponent_le hu1 hre
    calc (zOrd χ ρ : ℝ) * (u ^ ρ.re / ‖ρ‖) ≤ (zOrd χ ρ : ℝ) * (P / ‖ρ‖) := by gcongr
      _ = P * ((zOrd χ ρ : ℝ) / ‖ρ‖) := by ring
  have e4 : ‖∑ᶠ ρ ∈ ZerosBelow χ T, (zOrd χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖ ≤ P * (C2 * L ^ 2) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum, ← finsum_mem_eq_finite_toFinset_sum _ hfin]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact (hZ Q N χ hχ hg T (by linarith)).trans (mul_le_mul_of_nonneg_left q3 hC2)
  have key : C * (4 * L ^ 2 * (P + u / Q) + L ^ 2 * P + C2 * L ^ 2 * P) + P * (C2 * L ^ 2) =
      (C * (5 + C2) + C2) * (P * L ^ 2 + u / Q * L ^ 2) -
        (C * (1 + C2) + C2) * (u / Q * L ^ 2) := by ring
  have hnn : 0 ≤ (C * (1 + C2) + C2) * (u / Q * L ^ 2) := by positivity
  calc ‖psi0 χ u‖
      = ‖(psi0 χ u + ∑ᶠ ρ ∈ ZerosBelow χ T, (zOrd χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)) -
          ∑ᶠ ρ ∈ ZerosBelow χ T, (zOrd χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖ := by
        rw [add_sub_cancel_right]
    _ ≤ ‖psi0 χ u + ∑ᶠ ρ ∈ ZerosBelow χ T, (zOrd χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖ +
          ‖∑ᶠ ρ ∈ ZerosBelow χ T, (zOrd χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖ := norm_sub_le _ _
    _ ≤ C * (4 * L ^ 2 * (P + u / Q) + L ^ 2 * P + C2 * L ^ 2 * P) + P * (C2 * L ^ 2) := by
        refine add_le_add (hexp.trans ?_) e4
        exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add e1 e2) e3) hC.le
    _ ≤ (C * (5 + C2) + C2) * (P * L ^ 2 + u / Q * L ^ 2) := by rw [key]; linarith
end Formalism.MainNotions.ShortIntervalPrimes
