-- Prove2me | solution 1 for FirstPassageLinearTransport.shellLog_rpow_criticalMultiplierExponent_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:30:26.574431+00:00
-- url     : https://prove2.me/submissions/f8585e3b-0069-4fe0-a2a5-c3dc80e4a27b

import Definitions.hex_56.hex_25.Def_FirstPassageLinearTransport_TimeoutEndpointNaturalDensity
import Definitions.hex_a0.hex_67.Def_FirstPassageLinearTransport_PolylogExceptionalCount
import Definitions.hex_c3.hex_c0.Def_FirstPassageLinearTransport_CriticalEndpointConsequences
import Theorems.hex_08.hex_51.Thm_FirstPassageLinearTransport_criticalMultiplierExponent_nonneg
import Theorems.hex_2e.hex_19.Thm_FirstPassageLinearTransport_shellRank_rpow_criticalMultiplierExponent
import Theorems.hex_93.hex_1e.Thm_FirstPassageLinearTransport_StageSetup_lowerTolerance_M0
import Theorems.hex_d7.hex_5b.Thm_FirstPassageLinearTransport_ballotWordValue_cons
import Theorems.hex_85.hex_1d.Thm_FirstPassageLinearTransport_ballotWordValue_scale
import Theorems.hex_55.hex_13.Thm_FirstPassageLinearTransport_ballotWordValue_zero
import Theorems.hex_34.hex_01.Thm_FirstPassageLinearTransport_boolParityCode_eq_word
import Theorems.hex_ba.hex_43.Thm_FirstPassageLinearTransport_bootstrapC_zero
import Theorems.hex_9f.hex_ee.Thm_FirstPassageLinearTransport_bootstrapD_zero
import Theorems.hex_20.hex_fe.Thm_FirstPassageLinearTransport_bootstrapSet_zero
import Theorems.hex_97.hex_94.Thm_FirstPassageLinearTransport_card_boolSupport_cons
import Theorems.hex_d9.hex_17.Thm_FirstPassageLinearTransport_mem_dyadicShell
import Theorems.hex_46.hex_5c.Thm_FirstPassageLinearTransport_mem_firstBadLandingEnvelope
import Theorems.hex_5b.hex_f5.Thm_FirstPassageLinearTransport_mem_generatedFirstBadSources
import Theorems.hex_58.hex_db.Thm_FirstPassageLinearTransport_mem_landingBad
import Theorems.hex_4a.hex_2e.Thm_FirstPassageLinearTransport_mem_lossFilteredTaggedFiber
import Theorems.hex_7a.hex_bb.Thm_FirstPassageLinearTransport_mem_lossFilteredTransportedSources
import Theorems.hex_8f.hex_2a.Thm_FirstPassageLinearTransport_mem_lossFilteredTransportedSourcesAtTimes
import Theorems.hex_b0.hex_04.Thm_FirstPassageLinearTransport_mem_prefixBad
import Theorems.hex_ff.hex_0d.Thm_FirstPassageLinearTransport_mem_shrinkingFeasibleTimes
import Theorems.hex_79.hex_d6.Thm_FirstPassageLinearTransport_mem_shrinkingFirstBadSourcesAtRank
import Theorems.hex_ad.hex_12.Thm_FirstPassageLinearTransport_mem_taggedFiber
import Theorems.hex_07.hex_0c.Thm_FirstPassageLinearTransport_mem_timeoutFirstBadSourcesAtRank
import Theorems.hex_7f.hex_c0.Thm_FirstPassageLinearTransport_mem_timeoutHighFirstBadSourcesAtRank
import Theorems.hex_ed.hex_2f.Thm_FirstPassageLinearTransport_mem_transportedSources
import Theorems.hex_1e.hex_27.Thm_FirstPassageLinearTransport_oddCount_zero
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_orbit_zero
import Theorems.hex_b4.hex_93.Thm_FirstPassageLinearTransport_parityBit_zero
import Theorems.hex_8a.hex_4f.Thm_FirstPassageLinearTransport_rawFirstPassageTime_self
import Theorems.hex_a8.hex_93.Thm_FirstPassageLinearTransport_rawOrbit_zero
import Theorems.hex_87.hex_5b.Thm_FirstPassageLinearTransport_shortcutFirstPassageTime_self
import Theorems.hex_69.hex_4c.Thm_FirstPassageLinearTransport_shortcut_zero
import Theorems.hex_24.hex_99.Thm_FirstPassageLinearTransport_shrinkingHighSetup_M0
import Theorems.hex_60.hex_2d.Thm_FirstPassageLinearTransport_stageClock_zero
import Theorems.hex_2d.hex_0f.Thm_FirstPassageLinearTransport_stageOrbit_zero
import Theorems.hex_7b.hex_91.Thm_FirstPassageLinearTransport_stoppedBallotValue_cons
attribute [local simp] FirstPassageLinearTransport.StageSetup.lowerTolerance_M0
attribute [local simp] FirstPassageLinearTransport.ballotWordValue_cons
attribute [local simp] FirstPassageLinearTransport.ballotWordValue_scale
attribute [local simp] FirstPassageLinearTransport.ballotWordValue_zero
attribute [local simp] FirstPassageLinearTransport.boolParityCode_eq_word
attribute [local simp] FirstPassageLinearTransport.bootstrapC_zero
attribute [local simp] FirstPassageLinearTransport.bootstrapD_zero
attribute [local simp] FirstPassageLinearTransport.bootstrapSet_zero
attribute [local simp] FirstPassageLinearTransport.card_boolSupport_cons
attribute [local simp] FirstPassageLinearTransport.mem_dyadicShell
attribute [local simp] FirstPassageLinearTransport.mem_firstBadLandingEnvelope
attribute [local simp] FirstPassageLinearTransport.mem_generatedFirstBadSources
attribute [local simp] FirstPassageLinearTransport.mem_landingBad
attribute [local simp] FirstPassageLinearTransport.mem_lossFilteredTaggedFiber
attribute [local simp] FirstPassageLinearTransport.mem_lossFilteredTransportedSources
attribute [local simp] FirstPassageLinearTransport.mem_lossFilteredTransportedSourcesAtTimes
attribute [local simp] FirstPassageLinearTransport.mem_prefixBad
attribute [local simp] FirstPassageLinearTransport.mem_shrinkingFeasibleTimes
attribute [local simp] FirstPassageLinearTransport.mem_shrinkingFirstBadSourcesAtRank
attribute [local simp] FirstPassageLinearTransport.mem_taggedFiber
attribute [local simp] FirstPassageLinearTransport.mem_timeoutFirstBadSourcesAtRank
attribute [local simp] FirstPassageLinearTransport.mem_timeoutHighFirstBadSourcesAtRank
attribute [local simp] FirstPassageLinearTransport.mem_transportedSources
attribute [local simp] FirstPassageLinearTransport.oddCount_zero
attribute [local simp] FirstPassageLinearTransport.orbit_zero
attribute [local simp] FirstPassageLinearTransport.parityBit_zero
attribute [local simp] FirstPassageLinearTransport.rawFirstPassageTime_self
attribute [local simp] FirstPassageLinearTransport.rawOrbit_zero
attribute [local simp] FirstPassageLinearTransport.shortcutFirstPassageTime_self
attribute [local simp] FirstPassageLinearTransport.shortcut_zero
attribute [local simp] FirstPassageLinearTransport.shrinkingHighSetup_M0
attribute [local simp] FirstPassageLinearTransport.stageClock_zero
attribute [local simp] FirstPassageLinearTransport.stageOrbit_zero
attribute [local simp] FirstPassageLinearTransport.stoppedBallotValue_cons



set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Real Topology
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution
    (U : ℕ → ℝ) {M n : ℕ} (hM : 1 ≤ M)
    (hnShell : n ∈ dyadicShell M) :
    (Real.log n) ^ (criticalMultiplierExponent U M) ≤
      (2 : ℝ) ^ (criticalMultiplierTerminalRank U M) := by
  let x : ℝ := (M : ℝ) + 2
  have hn : 0 < n := by
    have hnLower := (mem_dyadicShell.mp hnShell).1
    have : 0 < 2 ^ M := pow_pos (by omega) _
    omega
  have hnUpperR : (n : ℝ) < ((2 ^ (M + 1) : ℕ) : ℝ) := by
    exact_mod_cast (mem_dyadicShell.mp hnShell).2
  have hlogUpper := Real.strictMonoOn_log
    (Set.mem_Ioi.mpr (by exact_mod_cast hn : (0 : ℝ) < n))
    (Set.mem_Ioi.mpr
      (by positivity : (0 : ℝ) < ((2 ^ (M + 1) : ℕ) : ℝ))) hnUpperR
  norm_num only [Nat.cast_pow, Nat.cast_ofNat] at hlogUpper
  rw [Real.log_pow] at hlogUpper
  push_cast at hlogUpper
  have hlogTwoLt : Real.log 2 < 1 :=
    Real.log_two_lt_d9.trans (by norm_num)
  have hlogx : Real.log n ≤ x := by
    dsimp [x]
    have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith
  have hlogn0 : 0 ≤ Real.log n :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hpow := Real.rpow_le_rpow hlogn0 hlogx
    (criticalMultiplierExponent_nonneg U M)
  calc
    (Real.log n) ^ (criticalMultiplierExponent U M) ≤
        x ^ (criticalMultiplierExponent U M) := hpow
    _ = (2 : ℝ) ^ (criticalMultiplierTerminalRank U M) := by
      simpa [x] using shellRank_rpow_criticalMultiplierExponent U M
end FirstPassageLinearTransport
