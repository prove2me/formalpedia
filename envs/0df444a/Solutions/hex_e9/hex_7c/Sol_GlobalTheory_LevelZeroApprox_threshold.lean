-- Prove2me | solution 1 for GlobalTheory.LevelZeroApprox.threshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:21:01.678776+00:00
-- url     : https://prove2.me/submissions/2f0137f1-ae75-4853-ae0a-9cd32c5382c3

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_d6.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CccoefMono
import Definitions.hex_51.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CutoffCompactApproximantsConvergeDecayClassStatement
import Definitions.hex_52.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliProductLevelZeroPairingNormLeStatement
import Definitions.hex_7e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliProductLevelZeroPairingSesquilinearStatement
import Definitions.hex_64.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroPairingCompactApproximantsCauchyBound
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open GlobalTheory GlobalTheory.LevelZeroApprox
namespace GlobalTheory.LevelZeroApprox
theorem _root_.solution (k r N l : ℕ) (hl : l ≤ N) :
    B.AB k r + 1 + 2 * ((r : ℝ) + 1) * ((5 + l * (2 * r + k + 1) : ℕ) : ℝ) ≤
      20 * ((r : ℝ) + 1) ^ 4 * ((N : ℝ) * (2 * (r : ℝ) + k + 1) ^ 2 + (2 * (r : ℝ) + k + 1) ^ 3) := by
  unfold B.AB
  push_cast
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hlN : (l : ℝ) ≤ N := by exact_mod_cast hl
  set ρ : ℝ := (r : ℝ) + 1 with hρ
  set ν : ℝ := 2 * (r : ℝ) + k + 1 with hν
  have hρ1 : 1 ≤ ρ := by linarith
  have hν1 : 1 ≤ ν := by linarith
  have hkr : (k : ℝ) + r ≤ ν := by linarith
  have h4 : ρ ≤ ρ ^ 4 := le_self_pow₀ hρ1 (by norm_num)
  have h2 : ν ≤ ν ^ 2 := le_self_pow₀ hν1 (by norm_num)
  have h3 : ν ≤ ν ^ 3 := le_self_pow₀ hν1 (by norm_num)
  have hS : (l : ℝ) * ν + ν ≤ N * ν ^ 2 + ν ^ 3 :=
    add_le_add (mul_le_mul hlN h2 (by linarith) (by linarith)) h3
  have hlν : 0 ≤ (l : ℝ) * ν := by positivity
  have h5 : 20 * ρ * ((l : ℝ) * ν + ν) ≤ 20 * ρ ^ 4 * (N * ν ^ 2 + ν ^ 3) :=
    mul_le_mul (by linarith) hS (by linarith) (by positivity)
  refine le_trans ?_ h5
  have a1 : ((k : ℝ) + r) * ρ ≤ ν * ρ := mul_le_mul_of_nonneg_right hkr (by linarith)
  have a2 : ρ ≤ ν * ρ := le_mul_of_one_le_left (by linarith) hν1
  have a3 : 0 ≤ ρ * ((l : ℝ) * ν) := by positivity
  nlinarith
end GlobalTheory.LevelZeroApprox
