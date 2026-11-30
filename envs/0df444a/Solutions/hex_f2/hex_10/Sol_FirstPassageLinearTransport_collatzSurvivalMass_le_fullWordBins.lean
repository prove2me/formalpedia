-- Prove2me | solution 1 for FirstPassageLinearTransport.collatzSurvivalMass_le_fullWordBins
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:07:23.300856+00:00
-- url     : https://prove2.me/submissions/937678c4-11c4-4aa4-bcea-df72fab85cbf

import Definitions.hex_53.hex_77.Def_FirstPassageLinearTransport_TimeoutCore
import Definitions.hex_7d.hex_01.Def_FirstPassageLinearTransport_FiniteBallot
import Definitions.hex_05.hex_ce.Def_FirstPassageLinearTransport_TimeoutDensity
import Theorems.hex_8f.hex_2d.Thm_FirstPassageLinearTransport_wordSurvivesFrom_terminal
import Theorems.hex_67.hex_ce.Thm_FirstPassageLinearTransport_collatzFullBarrierBinEvent_at_index
import Theorems.hex_fb.hex_93.Thm_FirstPassageLinearTransport_collatzTerminalBinIndex_lt
import Theorems.hex_46.hex_3a.Thm_FirstPassageLinearTransport_collatzFullBarrierBinIndicator_nonneg
import Theorems.hex_d7.hex_5b.Thm_FirstPassageLinearTransport_ballotWordValue_cons
import Theorems.hex_85.hex_1d.Thm_FirstPassageLinearTransport_ballotWordValue_scale
import Theorems.hex_55.hex_13.Thm_FirstPassageLinearTransport_ballotWordValue_zero
import Theorems.hex_70.hex_cf.Thm_FirstPassageLinearTransport_bernoulliWordWeight_nonneg
import Theorems.hex_34.hex_01.Thm_FirstPassageLinearTransport_boolParityCode_eq_word
import Theorems.hex_ba.hex_43.Thm_FirstPassageLinearTransport_bootstrapC_zero
import Theorems.hex_9f.hex_ee.Thm_FirstPassageLinearTransport_bootstrapD_zero
import Theorems.hex_20.hex_fe.Thm_FirstPassageLinearTransport_bootstrapSet_zero
import Theorems.hex_97.hex_94.Thm_FirstPassageLinearTransport_card_boolSupport_cons
import Theorems.hex_d9.hex_17.Thm_FirstPassageLinearTransport_mem_dyadicShell
import Theorems.hex_b0.hex_04.Thm_FirstPassageLinearTransport_mem_prefixBad
import Theorems.hex_ad.hex_12.Thm_FirstPassageLinearTransport_mem_taggedFiber
import Theorems.hex_ed.hex_2f.Thm_FirstPassageLinearTransport_mem_transportedSources
import Theorems.hex_1e.hex_27.Thm_FirstPassageLinearTransport_oddCount_zero
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_orbit_zero
import Theorems.hex_b4.hex_93.Thm_FirstPassageLinearTransport_parityBit_zero
import Theorems.hex_69.hex_4c.Thm_FirstPassageLinearTransport_shortcut_zero
import Theorems.hex_60.hex_2d.Thm_FirstPassageLinearTransport_stageClock_zero
import Theorems.hex_2d.hex_0f.Thm_FirstPassageLinearTransport_stageOrbit_zero
import Theorems.hex_7b.hex_91.Thm_FirstPassageLinearTransport_stoppedBallotValue_cons
attribute [local simp] FirstPassageLinearTransport.ballotWordValue_cons
attribute [local simp] FirstPassageLinearTransport.ballotWordValue_scale
attribute [local simp] FirstPassageLinearTransport.ballotWordValue_zero
attribute [local simp] FirstPassageLinearTransport.boolParityCode_eq_word
attribute [local simp] FirstPassageLinearTransport.bootstrapC_zero
attribute [local simp] FirstPassageLinearTransport.bootstrapD_zero
attribute [local simp] FirstPassageLinearTransport.bootstrapSet_zero
attribute [local simp] FirstPassageLinearTransport.card_boolSupport_cons
attribute [local simp] FirstPassageLinearTransport.mem_dyadicShell
attribute [local simp] FirstPassageLinearTransport.mem_prefixBad
attribute [local simp] FirstPassageLinearTransport.mem_taggedFiber
attribute [local simp] FirstPassageLinearTransport.mem_transportedSources
attribute [local simp] FirstPassageLinearTransport.oddCount_zero
attribute [local simp] FirstPassageLinearTransport.orbit_zero
attribute [local simp] FirstPassageLinearTransport.parityBit_zero
attribute [local simp] FirstPassageLinearTransport.shortcut_zero
attribute [local simp] FirstPassageLinearTransport.stageClock_zero
attribute [local simp] FirstPassageLinearTransport.stageOrbit_zero
attribute [local simp] FirstPassageLinearTransport.stoppedBallotValue_cons



set_option autoImplicit true
open FirstPassageLinearTransport
open scoped BigOperators
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution
    {m Q : ℕ} {B : ℝ}
    (hQ : m + ⌈B⌉₊ + 2 ≤ Q) :
    weightedSurvivalWordMass (1 / 2) collatzLogIncrement (-B) m 0 ≤
      ∑ q ∈ Finset.range Q,
        collatzFullWordMass (1 / 2) m B (q : ℝ) := by
  classical
  unfold weightedSurvivalWordMass collatzFullWordMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro v _hv
  by_cases hsurv : wordSurvivesFrom (-B) collatzLogIncrement m 0 v
  · have hterminal := wordSurvivesFrom_terminal hsurv
    have hnonneg : 0 ≤ B + wordIncrementSum collatzLogIncrement v := by
      linarith
    have hindex := collatzTerminalBinIndex_lt hnonneg
    have hindexQ : collatzTerminalBinIndex B v ∈ Finset.range Q := by
      simp only [Finset.mem_range]
      omega
    have hevent := collatzFullBarrierBinEvent_at_index hsurv
    calc
      bernoulliWordWeight (1 / 2) v *
          (if wordSurvivesFrom (-B) collatzLogIncrement m 0 v then 1 else 0) =
          bernoulliWordWeight (1 / 2) v *
            collatzFullBarrierBinIndicator B (collatzTerminalBinIndex B v) v := by
        simp [hsurv, collatzFullBarrierBinIndicator, hevent]
      _ ≤ ∑ q ∈ Finset.range Q,
          bernoulliWordWeight (1 / 2) v *
            collatzFullBarrierBinIndicator B (q : ℝ) v := by
        exact Finset.single_le_sum
          (f := fun q : ℕ => bernoulliWordWeight (1 / 2) v *
            collatzFullBarrierBinIndicator B (q : ℝ) v)
          (fun q _hq => mul_nonneg
            (bernoulliWordWeight_nonneg (by norm_num) (by norm_num) v)
            (collatzFullBarrierBinIndicator_nonneg B (q : ℝ) v))
          hindexQ
  · simp only [hsurv, if_false, mul_zero]
    exact Finset.sum_nonneg fun q _hq =>
      mul_nonneg
        (bernoulliWordWeight_nonneg (by norm_num) (by norm_num) v)
        (collatzFullBarrierBinIndicator_nonneg B (q : ℝ) v)
end FirstPassageLinearTransport
