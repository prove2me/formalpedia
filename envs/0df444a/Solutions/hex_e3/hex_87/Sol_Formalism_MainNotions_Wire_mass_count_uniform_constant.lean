-- Prove2me | solution 1 for Formalism.MainNotions.Wire.mass_count_uniform_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T06:06:52.036481+00:00
-- url     : https://prove2.me/submissions/14052d87-b77a-4788-b909-8271f0146e6b

import Definitions.hex_7a.hex_57.Def_Formalism_SharpRestriction_SmoothDesignExistence_DesignExistsDes
import Definitions.hex_51.hex_77.Def_Formalism_SharpRestriction_SmoothDesignExistence_LinkGLOBALPk
import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_84.hex_c9.Def_Formalism_SharpRestriction_GlobalSchurBounds_PropositionTwoFiveFamilyOfAdmitted
import Definitions.hex_6f.hex_fd.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_Imports
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Definitions.hex_01.hex_12.Def_Formalism_SharpRestriction_SmoothDesignExistence_AtMostOneExceptionalRealCharacter
import Definitions.hex_fa.hex_7f.Def_Formalism_LocalToGlobal_GlobalTheory_LossRequirementsOfSmallShares
import Definitions.hex_00.hex_ff.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLd
import Definitions.hex_d7.hex_32.Def_Formalism_LocalToGlobal_Divisibility_BrJoint
import Definitions.hex_5b.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_LogXLowerFamilyOfTheorems
import Theorems.hex_6d.hex_f6.Thm_Formalism_BehrendSets_Select_step
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_ef.hex_db.Thm_Formalism_ELL_FormalGroupPointsSubgroup_sub_le
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_49.hex_fd.Thm_Formalism_ELL_FormalGroupPointsTorsion_sub_le
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_7c.hex_a2.Thm_Formalism_FG_FormalGroupCoefficients_lin
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_65.hex_e2.Thm_Formalism_HermitianLattices_Ext_L3_HU_Newton_step
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_85.hex_df.Thm_Formalism_HermitianLattices_TraceIntegrality_moduli_arithmetic_bound
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_82.hex_6d.Thm_Formalism_L2_Col_Dat_Ok_f_le_k
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_8e.hex_ae.Thm_Formalism_L2_Th1_F_ThreeTermRelation_step
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_d9.hex_7f.Thm_Formalism_MainNotions_BridgeLemma_f_le_k
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_ea.hex_80.Thm_Formalism_MainNotions_J_nums_basic
import Theorems.hex_8f.hex_3c.Thm_Formalism_MainNotions_flipTwoThree_numbers_of_nums
import Theorems.hex_cc.hex_3c.Thm_Formalism_MainNotions_flipTwoThree_nums_basic
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_88.hex_c8.Thm_Formalism_SLP_P_step
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_00.hex_8e.Thm_PI_RayBoundIQW_HData_le
import Theorems.hex_5f.hex_b3.Thm_PI_RayBoundIQW_key
import Theorems.hex_d7.hex_15.Thm_PI_UnimodularOrthogonalQuadratic_Loc_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Wire
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.MainNotions.flipTwoThree
namespace Formalism.MainNotions.Wire
theorem _root_.solution (C₀ : ℝ) (h2 : 2 ≤ C₀) : ∃ C : ℝ, ∀ (Cn : ℝ) (D : D7) (x : ℝ), MsCount D C₀ → Conclusion1 D Cn C x := by
  obtain ⟨C, hC⟩ := Formalism.HermitianLattices.TraceIntegrality.moduli_arithmetic_bound C₀ (by linarith)
  refine ⟨2 * max C 0, fun Cn D x hM u b L b' Sc eta hN hT => ?_⟩
  obtain ⟨hL1, hCn, h4, hbb⟩ := nums_basic hN
  have hNum := numbers_of_nums 1 le_rfl (by have := hN.2.2.2.2.2.2.2.2.2.2.2.2.2.1; linarith) hN
  have hb0 : 0 < b := hN.1
  have hx2 : 2 ≤ x := hN.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv1 : 1 ≤ D.host.v := hNum.one_le_v
  set lT := Real.log (Tu D u) with hlT
  set lg := Real.log ((D.host.g 0 : ℝ) * D.host.g 1) with hlg
  have hlT0 : 0 ≤ lT := hNum.logT_nonneg
  have hlg0 : 0 ≤ lg := hNum.logg_nonneg
  have hT1 : (1 : ℝ) ≤ (Tu D u : ℝ) := by exact_mod_cast (D.mem u).A.T_prime.one_lt.le
  have hxb : b ≤ x * b := by nlinarith
  have hxbv : x * b ≤ x * b * D.host.v := le_mul_of_one_le_right (by positivity) hv1
  have hNle : (D.R.N D.R.m : ℝ) ≤ x * b * D.host.v := by
    have h1 := hNum.lin
    have h0 : (0 : ℝ) ≤ (D.R.N D.R.m : ℝ) := by positivity
    have : (D.R.N D.R.m : ℝ) ≤ (D.R.N D.R.m : ℝ) * L := le_mul_of_one_le_right h0 hL1
    linarith
  have hlogn : ∀ n : ℕ, 1 ≤ n → n ≤ D.R.N D.R.m → Real.log n ≤ L := fun n h1 h2 => by
    refine le_trans (Real.log_le_log (by exact_mod_cast h1) ?_) hNum.log_av
    have : (n : ℝ) ≤ (D.R.N D.R.m : ℝ) := by exact_mod_cast h2
    linarith
  have hf1 : 1 ≤ D.R.f := by unfold Ranks.f Ranks.n; have := And.intro (Nat.one_le_two_pow (n := D.R.e)) (show 0 < D.R.ord by positivity); omega
  have hfN : D.R.f ≤ D.R.N D.R.m := by
    have := D.R.f_le_k
    unfold Ranks.f Ranks.n Ranks.N
    omega
  have hlv : Real.log D.host.v ≤ L := by
    refine le_trans (Real.log_le_log (by linarith) ?_) hNum.log_av
    have : (1 : ℝ) ≤ x * b := by nlinarith
    exact le_mul_of_one_le_left (by linarith) this
  have step : ∀ (n : ℕ) (logh : ℝ), 1 ≤ n → n ≤ D.R.N D.R.m → logh ≤ msBound D u C₀ n →
      logh ≤ 2 * max C 0 * D.R.f * (D.R.N D.R.m : ℝ) ^ 2 * (L + lT + lg) := by
    intro n logh hn1 hnN hh
    have hfn : (0 : ℝ) ≤ (D.R.f : ℝ) * (n : ℝ) ^ 2 := by positivity
    have key := hC D.R.f n D.host.v (Tu D u) L (lT + lg) _ logh hf1 hn1 hv1 hT1 hL1 (by linarith)
      (hlogn _ hf1 hfN) (hlogn _ hn1 hnN) hlv rfl (by
        refine le_trans hh ?_
        unfold msBound
        have e1 : 2 * (D.R.f : ℝ) * (n : ℝ) ^ 2 * (lT + lg) ≤
            (D.R.f : ℝ) * n * lT + C₀ * D.R.f * (n : ℝ) ^ 2 * (lT + lg) := by
          have a1 : 0 ≤ (D.R.f : ℝ) * n * lT := by positivity
          have a2 : 2 * ((D.R.f : ℝ) * (n : ℝ) ^ 2 * (lT + lg)) ≤ C₀ * ((D.R.f : ℝ) * (n : ℝ) ^ 2 * (lT + lg)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
          linarith
        linarith)
    refine le_trans key ?_
    have hn2 : (n : ℝ) ^ 2 ≤ (D.R.N D.R.m : ℝ) ^ 2 := by
      have : (n : ℝ) ≤ (D.R.N D.R.m : ℝ) := by exact_mod_cast hnN
      exact pow_le_pow_left₀ (by positivity) this 2
    have hCp : C ≤ max C 0 := le_max_left _ _
    have hCp0 : 0 ≤ max C 0 := le_max_right _ _
    generalize max C 0 = Cp at hCp hCp0
    calc C * D.R.f * (n : ℝ) ^ 2 * (L + lT + (lT + lg))
        = C * ((D.R.f : ℝ) * (n : ℝ) ^ 2 * (L + lT + (lT + lg))) := by ring
      _ ≤ Cp * ((D.R.f : ℝ) * (n : ℝ) ^ 2 * (L + lT + (lT + lg))) :=
          mul_le_mul_of_nonneg_right hCp (by positivity)
      _ ≤ Cp * ((D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2 * (2 * (L + lT + lg))) := by
          refine mul_le_mul_of_nonneg_left ?_ hCp0
          refine mul_le_mul (mul_le_mul_of_nonneg_left hn2 (by positivity)) (by linarith) (by positivity)
            (by positivity)
      _ = 2 * Cp * D.R.f * (D.R.N D.R.m : ℝ) ^ 2 * (L + lT + lg) := by ring
  obtain ⟨m1, m2⟩ := hM u hT
  have hk := D.R.m_add_three_le_k
  refine ⟨fun i hi => step _ _ ?_ ?_ (m1 i hi), step _ _ ?_ (Nat.sub_le _ _) m2⟩
  · unfold Ranks.N; omega
  · unfold Ranks.N; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
  · unfold Ranks.N; omega
end Formalism.MainNotions.Wire
