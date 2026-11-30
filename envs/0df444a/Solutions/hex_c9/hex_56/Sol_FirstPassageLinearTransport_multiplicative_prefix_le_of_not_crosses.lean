-- Prove2me | solution 1 for FirstPassageLinearTransport.multiplicative_prefix_le_of_not_crosses
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:16:11.041828+00:00
-- url     : https://prove2.me/submissions/f053252a-875e-4194-a16f-643afc1d6cfc

import Definitions.hex_fb.hex_b8.Def_FirstPassageLinearTransport_NaturalDensityDescent
import Definitions.hex_05.hex_ce.Def_FirstPassageLinearTransport_TimeoutDensity
import Definitions.hex_15.hex_c5.Def_FirstPassageLinearTransport_RawDynamics
import Definitions.hex_7d.hex_6f.Def_FirstPassageLinearTransport_OrbitCeiling
import Theorems.hex_f1.hex_fa.Thm_FirstPassageLinearTransport_ballotMultiplier_boolParityWord_zero
import Theorems.hex_d7.hex_5b.Thm_FirstPassageLinearTransport_ballotWordValue_cons
import Theorems.hex_85.hex_1d.Thm_FirstPassageLinearTransport_ballotWordValue_scale
import Theorems.hex_55.hex_13.Thm_FirstPassageLinearTransport_ballotWordValue_zero
import Theorems.hex_34.hex_01.Thm_FirstPassageLinearTransport_boolParityCode_eq_word
import Theorems.hex_52.hex_a2.Thm_FirstPassageLinearTransport_boolParityWord_tail
import Theorems.hex_ba.hex_43.Thm_FirstPassageLinearTransport_bootstrapC_zero
import Theorems.hex_9f.hex_ee.Thm_FirstPassageLinearTransport_bootstrapD_zero
import Theorems.hex_20.hex_fe.Thm_FirstPassageLinearTransport_bootstrapSet_zero
import Theorems.hex_97.hex_94.Thm_FirstPassageLinearTransport_card_boolSupport_cons
import Theorems.hex_d9.hex_17.Thm_FirstPassageLinearTransport_mem_dyadicShell
import Theorems.hex_b0.hex_04.Thm_FirstPassageLinearTransport_mem_prefixBad
import Theorems.hex_ad.hex_12.Thm_FirstPassageLinearTransport_mem_taggedFiber
import Theorems.hex_ed.hex_2f.Thm_FirstPassageLinearTransport_mem_transportedSources
import Theorems.hex_83.hex_f3.Thm_FirstPassageLinearTransport_oddCount_succ_shift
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
open Filter
open scoped Real Topology
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution :
    ∀ {r n : ℕ} {u z : ℝ},
      0 ≤ z →
      ¬crossesMultiplicativeFrom u r z (boolParityWord r n) →
      ∀ H : ℕ, H ≤ r →
        z * ((3 : ℝ) ^ oddCount n H / (2 : ℝ) ^ H) ≤ u := by
  intro r
  induction r with
  | zero =>
      intro n u z hz hsafe H hHr
      have hH : H = 0 := by omega
      subst H
      have hzu : z ≤ u := le_of_not_gt (by
        simpa [crossesMultiplicativeFrom] using hsafe)
      simpa using hzu
  | succ r ih =>
      intro n u z hz hsafe H hHr
      have hdecomp :
          ¬u < z ∧
            ¬crossesMultiplicativeFrom u r
              (z * ballotMultiplier (boolParityWord (r + 1) n 0))
              (boolParityWord r (shortcut n)) := by
        have hraw :
            ¬u < z ∧
              ¬crossesMultiplicativeFrom u r
                (z * ballotMultiplier (boolParityWord (r + 1) n 0))
                (fun i => boolParityWord (r + 1) n i.succ) := by
          simpa [crossesMultiplicativeFrom] using hsafe
        simpa [boolParityWord_tail] using hraw
      rcases hdecomp with ⟨hcurrent, htail⟩
      cases H with
      | zero =>
          simpa using (le_of_not_gt hcurrent)
      | succ H =>
          have hHr' : H ≤ r := by omega
          have hmult0 : 0 ≤ ballotMultiplier
              (boolParityWord (r + 1) n 0) := by
            cases hbit : boolParityWord (r + 1) n 0 <;>
              norm_num [ballotMultiplier, hbit]
          have hchild := ih
            (n := shortcut n) (u := u)
            (z := z * ballotMultiplier (boolParityWord (r + 1) n 0))
            (mul_nonneg hz hmult0) htail H hHr'
          rw [ballotMultiplier_boolParityWord_zero] at hchild
          rw [oddCount_succ_shift]
          rw [pow_add, pow_succ]
          convert hchild using 1 <;> ring
end FirstPassageLinearTransport
