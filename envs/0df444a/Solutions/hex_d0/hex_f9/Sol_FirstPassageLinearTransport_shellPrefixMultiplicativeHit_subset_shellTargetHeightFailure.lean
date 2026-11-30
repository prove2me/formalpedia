-- Prove2me | solution 1 for FirstPassageLinearTransport.shellPrefixMultiplicativeHit_subset_shellTargetHeightFailure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:36:32.791195+00:00
-- url     : https://prove2.me/submissions/d5f57a5a-a2d0-4066-abb8-b67439dad40f

import Definitions.hex_7d.hex_6f.Def_FirstPassageLinearTransport_OrbitCeiling
import Definitions.hex_09.hex_32.Def_FirstPassageLinearTransport_ReciprocalHeightObstruction
import Theorems.hex_df.hex_86.Thm_FirstPassageLinearTransport_exists_orbit_gt_mul_of_mem_shellPrefixMultiplicativeHit
import Theorems.hex_77.hex_05.Thm_FirstPassageLinearTransport_orbit_lower_by_halving
import Theorems.hex_d7.hex_5b.Thm_FirstPassageLinearTransport_ballotWordValue_cons
import Theorems.hex_85.hex_1d.Thm_FirstPassageLinearTransport_ballotWordValue_scale
import Theorems.hex_55.hex_13.Thm_FirstPassageLinearTransport_ballotWordValue_zero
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
import Theorems.hex_a8.hex_93.Thm_FirstPassageLinearTransport_rawOrbit_zero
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
attribute [local simp] FirstPassageLinearTransport.rawOrbit_zero
attribute [local simp] FirstPassageLinearTransport.shortcut_zero
attribute [local simp] FirstPassageLinearTransport.stageClock_zero
attribute [local simp] FirstPassageLinearTransport.stageOrbit_zero
attribute [local simp] FirstPassageLinearTransport.stoppedBallotValue_cons



set_option autoImplicit true
open FirstPassageLinearTransport
open scoped BigOperators Real
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution
    {M h : ℕ} (hhM : h ≤ M) {u : ℝ} {f : ℕ → ℝ}
    (htarget : ∀ n : ℕ, n ∈ dyadicShell M →
      f n < (n : ℝ) / (2 : ℝ) ^ h) :
    shellPrefixMultiplicativeHit M h hhM u ⊆
      shellTargetHeightFailure M f u := by
  classical
  intro n hn
  simp only [shellTargetHeightFailure, Finset.mem_filter,
    Finset.mem_univ, true_and]
  intro hwitness
  obtain ⟨k, hkTarget, hkHeight⟩ := hwitness
  have hhk : h < k := by
    by_contra hnot
    have hkh : k ≤ h := Nat.le_of_not_gt hnot
    have hnPosNat : 0 < n.1 :=
      (pow_pos (by omega) M).trans_le (mem_dyadicShell.mp n.2).1
    have hnPos : 0 < (n.1 : ℝ) := by exact_mod_cast hnPosNat
    have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ h :=
      pow_le_pow_right₀ (by norm_num) hkh
    have hdiv :
        (n.1 : ℝ) / (2 : ℝ) ^ h ≤
          (n.1 : ℝ) / (2 : ℝ) ^ k :=
      (div_le_div_iff_of_pos_left hnPos (by positivity) (by positivity)).2 hpow
    have hlower := orbit_lower_by_halving n.1 k
    linarith [htarget n.1 n.2]
  obtain ⟨j, hjh, hjHigh⟩ :=
    exists_orbit_gt_mul_of_mem_shellPrefixMultiplicativeHit hhM hn
  have hjk : j ≤ k := hjh.trans hhk.le
  exact (not_lt_of_ge (hkHeight j hjk)) hjHigh
end FirstPassageLinearTransport
