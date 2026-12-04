-- Prove2me | solution 1 for GlobalTheory.ThA.BpDict.const_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T19:06:56.78697+00:00
-- url     : https://prove2.me/submissions/9df00a2f-214d-4548-9c7c-e111e40b11cc

import Mathlib
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ThresholdProductsBounded
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_d4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselNormSqEqBigCellNormSq
import Definitions.hex_a9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselEnergyNormalisedFrameChangeStatement
import Definitions.hex_48.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalSquareEqHilbertSchmidtNormalisedVectorStatement
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentHaarMeasureRatioStatement
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_91.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBesselScaleBound
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.MainNotions.S GlobalTheory.ThA Formalism.QuantumDeterminants MeasureTheory Matrix
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.BpDict
namespace GlobalTheory.ThA.BpDict
theorem _root_.solution (r c n : ℕ) (b C₄ Cb G : ℝ) (hc : c ≤ (r + 1) ^ 2) (hb : 3 ≤ b) (hC : C₄ + 1 ≤ Cb)
    (hn : (n : ℝ) ≤ Cb * ((2 * r + 2 : ℕ) : ℝ) ^ 2) (hG : 0 < G) :
    (Real.pi ^ c) ^ 2 * (b ^ (C₄ * ((2 * r + 2 : ℕ) : ℝ) ^ 4) * G⁻¹ ^ n) ≤
      b ^ (Cb * ((2 * r + 2 : ℕ) : ℝ) ^ 4) * (max 1 (1 / G)) ^ (Cb * ((2 * r + 2 : ℕ) : ℝ) ^ 2) := by
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have h1 : (Real.pi ^ c) ^ 2 ≤ b ^ (((2 * r + 2 : ℕ) : ℝ) ^ 4) := by
    have hpi : Real.pi ≤ b ^ 2 := by nlinarith [Real.pi_le_four]
    calc (Real.pi ^ c) ^ 2 ≤ ((b ^ 2) ^ c) ^ 2 := by gcongr
      _ = b ^ (4 * c) := by ring
      _ ≤ b ^ ((2 * r + 2) ^ 4) := by
        refine pow_le_pow_right₀ hb1 ?_
        have : (r + 1) ^ 2 ≤ (r + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        have e : (2 * r + 2) ^ 4 = 16 * (r + 1) ^ 4 := by ring
        omega
      _ = _ := by rw [← Real.rpow_natCast]; push_cast; rfl
  have h2 : G⁻¹ ^ n ≤ (max 1 (1 / G)) ^ (Cb * ((2 * r + 2 : ℕ) : ℝ) ^ 2) := by
    calc G⁻¹ ^ n ≤ (max 1 (1 / G)) ^ n := by
          refine pow_le_pow_left₀ (by positivity) ?_ n
          rw [one_div]; exact le_max_right _ _
      _ = (max 1 (1 / G)) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hn
  rw [← mul_assoc]
  refine mul_le_mul ?_ h2 (by positivity) (by positivity)
  calc (Real.pi ^ c) ^ 2 * b ^ (C₄ * ((2 * r + 2 : ℕ) : ℝ) ^ 4)
      ≤ b ^ (((2 * r + 2 : ℕ) : ℝ) ^ 4) * b ^ (C₄ * ((2 * r + 2 : ℕ) : ℝ) ^ 4) := by gcongr
    _ = b ^ ((C₄ + 1) * ((2 * r + 2 : ℕ) : ℝ) ^ 4) := by rw [← Real.rpow_add hb0]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hb1 (by gcongr)
end GlobalTheory.ThA.BpDict
