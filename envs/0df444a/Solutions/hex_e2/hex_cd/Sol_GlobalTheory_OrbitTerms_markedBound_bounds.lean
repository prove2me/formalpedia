-- Prove2me | solution 1 for GlobalTheory.OrbitTerms.markedBound_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:13:31.450232+00:00
-- url     : https://prove2.me/submissions/9a495482-baf0-4b36-9585-01437e703200

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ParameterInequalitiesGood
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NT Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.BasicNotions NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.OrbitTerms
namespace GlobalTheory.OrbitTerms
theorem _root_.solution (δ : ℝ) (r : ℕ) (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    (1 / 10 : ℝ) ^ (6 * r + 1) ≤ Formalism.G0.markedBound δ r (Formalism.MainNotions.G.goodU δ) ∧
      Formalism.G0.markedBound δ r (Formalism.MainNotions.G.goodU δ) ≤ 1 := by
  unfold Formalism.G0.markedBound
  set u := Formalism.MainNotions.G.goodU δ with hu
  have hlo : 1 / δ ≤ (u : ℝ) := Nat.le_ceil _
  have hhi : (u : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlo' : 1 ≤ (u : ℝ) * δ := by rwa [div_le_iff₀ h0] at hlo
  have hhi' : (u : ℝ) * δ ≤ 1 + δ := by
    have := mul_le_mul_of_nonneg_right hhi.le h0.le
    rwa [add_mul, one_div, inv_mul_cancel₀ h0.ne', one_mul] at this
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h] at hlo'; norm_num at hlo'
    · exact h
  have hd0 : 0 ≤ 1 - δ := by linarith
  have hd1 : 1 - δ ≤ 1 := by linarith
  have hv1 : (2 * ((u / 2 : ℕ) : ℝ) ≤ u) := by
    have : 2 * (u / 2) ≤ u := by omega
    exact_mod_cast this
  have hv2 : ((u : ℝ) ≤ 2 * ((u / 2 : ℕ) : ℝ) + 1) := by
    have : u ≤ 2 * (u / 2) + 1 := by omega
    exact_mod_cast this
  set v : ℕ := u / 2 with hv
  have hB : (12 / 25 : ℝ) ≤ (1 - δ) ^ (v + 1) := by
    have := one_add_mul_le_pow (a := -δ) (by linarith) (v + 1)
    have e : (1 + -δ) = 1 - δ := by ring
    rw [e] at this
    push_cast at this
    nlinarith
  have hA : (1 / 5 : ℝ) ≤ (1 - δ) ^ u := by
    have h2 : (1 - δ) ^ ((v + 1) * 2) ≤ (1 - δ) ^ u :=
      pow_le_pow_of_le_one hd0 hd1 (by omega)
    rw [pow_mul] at h2
    nlinarith
  have hA1 : (1 - δ) ^ u ≤ 1 := pow_le_one₀ hd0 hd1
  have hC1 : (1 - δ) ^ (u - 1) ≤ 1 := pow_le_one₀ hd0 hd1
  have hC0 : 0 ≤ (1 - δ) ^ (u - 1) := pow_nonneg hd0 _
  have hCe : (1 - δ) * (1 - δ) ^ (u - 1) = (1 - δ) ^ u := by
    rw [← pow_succ']; congr 1; omega
  have hvd : (1 - δ) / 2 ≤ (v : ℝ) * δ := by nlinarith
  have hvd1 : (v : ℝ) * δ ≤ 1 := by nlinarith
  have hvd0 : 0 ≤ (v : ℝ) * δ := by positivity
  have hD : (1 / 10 : ℝ) ≤ (v : ℝ) * δ * (1 - δ) ^ (u - 1) := by
    have := mul_le_mul_of_nonneg_right hvd hC0
    nlinarith
  have hD1 : (v : ℝ) * δ * (1 - δ) ^ (u - 1) ≤ 1 := mul_le_one₀ hvd1 hC0 hC1
  constructor
  · have e : (1 / 10 : ℝ) ^ (6 * r + 1) = (1 / 10) ^ (3 * r + 1) * (1 / 10) ^ (3 * r) := by
      rw [← pow_add]; congr 1; ring
    rw [e]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) _)
      (pow_le_pow_left₀ (by norm_num) hD _) (by positivity) (by positivity)
  · exact mul_le_one₀ (pow_le_one₀ (by positivity) hA1) (by positivity)
      (pow_le_one₀ (by positivity) hD1)
end GlobalTheory.OrbitTerms
