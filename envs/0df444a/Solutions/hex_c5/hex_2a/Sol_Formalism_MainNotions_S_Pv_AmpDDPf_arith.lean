-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:45:32.753621+00:00
-- url     : https://prove2.me/submissions/b2691a17-4282-41b1-a3a4-e29301cde7dc

import Definitions.hex_65.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpOrbOfAmpDD
import Definitions.hex_97.hex_67.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NearParameterGap
import Definitions.hex_2a.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyFormalDegreeLowerBound
import Definitions.hex_93.hex_a3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_GapOfHypotheses
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Pv.AmpDD
namespace Formalism.MainNotions.S.Pv.AmpDDPf
theorem _root_.solution (N m s h Cl M AS AG : ℝ) (hN : 6 ≤ N) (hm2 : 2 ≤ m) (hmN : m ≤ N) (hs1 : 1 ≤ s) (hsm : s ≤ m)
    (hCl : 1000 ≤ Cl) (hh : 8 * Cl * N ^ 19 ≤ h) (hM : M ≤ m ^ 2 / 2) (_hM0 : 0 ≤ M) (hAS : AS ≤ 2 * N ^ 3)
    (hAS0 : 0 ≤ AS) (hAG : AG ≤ 4 * N ^ 3) (hAG0 : 0 ≤ AG) :
    120 * N ^ 3 ≤ h ∧ 2 * M * (AS + AG) + AG + 3 ≤ h / (8 * s) ∧
      9 * (m / 2) * N ^ 2 + 3 * AG + 3 ≤ h / (8 * s) ∧
      10 * (m / 2) ^ 2 * (AS + AG) + 2 * AG + 4 ≤ h / (8 * s) := by
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hs0 : (0 : ℝ) < s := by linarith
  have hsN : s ≤ N := le_trans hsm hmN
  have hm0 : (0 : ℝ) ≤ m := by linarith
  have h35 : N ^ 3 ≤ N ^ 5 := pow_le_pow_right₀ hN1 (by norm_num)
  have h319 : N ^ 3 ≤ N ^ 19 := pow_le_pow_right₀ hN1 (by norm_num)
  have h619 : N ^ 6 ≤ N ^ 19 := pow_le_pow_right₀ hN1 (by norm_num)
  have h15 : (1 : ℝ) ≤ N ^ 5 := one_le_pow₀ hN1
  have h19 : (0 : ℝ) ≤ N ^ 19 := pow_nonneg hN0 19
  have hClN : 1000 * N ^ 19 ≤ Cl * N ^ 19 := mul_le_mul_of_nonneg_right hCl h19
  have hmm : m ^ 2 ≤ N ^ 2 := by nlinarith
  have hMb : M ≤ N ^ 2 / 2 := by linarith
  have hA : AS + AG ≤ 6 * N ^ 3 := by linarith
  have hA0 : 0 ≤ AS + AG := by linarith
  have key : ∀ X : ℝ, X ≤ 30 * N ^ 5 → X ≤ h / (8 * s) := by
    intro X hX
    rw [le_div_iff₀ (by linarith)]
    have q1 : X * (8 * s) ≤ 30 * N ^ 5 * (8 * s) := mul_le_mul_of_nonneg_right hX (by linarith)
    have q2 : 30 * N ^ 5 * (8 * s) ≤ 30 * N ^ 5 * (8 * N) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have q3 : 30 * N ^ 5 * (8 * N) = 240 * N ^ 6 := by ring
    linarith
  refine ⟨by linarith, key _ ?_, key _ ?_, key _ ?_⟩
  · have q : M * (AS + AG) ≤ N ^ 2 / 2 * (6 * N ^ 3) := mul_le_mul hMb hA hA0 (by positivity)
    have e : N ^ 2 / 2 * (6 * N ^ 3) = 3 * N ^ 5 := by ring
    linarith
  · have q : m * N ^ 2 ≤ N * N ^ 2 := mul_le_mul_of_nonneg_right hmN (by positivity)
    have e : N * N ^ 2 = N ^ 3 := by ring
    linarith
  · have hm4 : (m / 2) ^ 2 ≤ N ^ 2 / 4 := by nlinarith
    have q : (m / 2) ^ 2 * (AS + AG) ≤ N ^ 2 / 4 * (6 * N ^ 3) := mul_le_mul hm4 hA hA0 (by positivity)
    have e : N ^ 2 / 4 * (6 * N ^ 3) = 3 / 2 * N ^ 5 := by ring
    linarith
end Formalism.MainNotions.S.Pv.AmpDDPf
