-- Prove2me | Theorems.hex_3c.hex_aa.Thm_AdaptiveRefresh_Main_RAMImplementation_insertDegLinkCode_correct
-- name    : AdaptiveRefresh.Main.RAMImplementation.insertDegLinkCode_correct
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:27:47.894497+00:00
-- url     : https://prove2.me/theorems/3caa2366-ef1f-522d-a8c5-05d9dfd1b504
-- title:
--   insertDegLinkCode_correct
-- statement:
--   Inserting a sampled edge increments the two endpoint degrees and prepares its incident-list registers.

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState
import Definitions.hex_e7.hex_0a.Def_AdaptiveRefresh_Main_RAMScanCode
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.insertDegLinkCode_correct (b : SampledBases) (s : ArithmeticState)
    (idx u v degU degV : ℕ) (hpc : s.pc = 0) (hh : s.halted = false) (hne : u ≠ v)
    (h0 : s.nr 0 = 0)
    (h103 : s.nr 103 = b.degHBase) (h104 : s.nr 104 = b.headHBase)
    (h105 : s.nr 105 = b.nextHBase) (h106 : s.nr 106 = b.prevHBase)
    (h20 : s.nr 20 = idx) (h22 : s.nr 22 = u) (h23 : s.nr 23 = v)
    (h24 : s.nr 24 = 1) (hdU : s.nm (b.degHBase + u) = degU)
    (hdV : s.nm (b.degHBase + v) = degV) :
    ∃ s1, (arithmeticStep insertDegLinkCode)^[15] s = s1 ∧
      s1.pc = 15 ∧ s1.halted = false ∧ s1.rm = s.rm ∧ s1.rr = s.rr ∧
      (∀ r < 20, s1.nr r = s.nr r) ∧ (∀ r, 40 ≤ r → r < 90 → s1.nr r = s.nr r) ∧
      (∀ r, 100 ≤ r → s1.nr r = s.nr r) ∧
      s1.nr 0 = 0 ∧ s1.nr 20 = idx ∧ s1.nr 23 = v ∧ s1.nr 24 = 1 ∧ s1.nr 25 = b.headHBase ∧
      s1.nr 90 = b.headHBase + u ∧ s1.nr 91 = b.nextHBase ∧ s1.nr 92 = b.prevHBase ∧
      s1.nr 93 = 2 * idx + 1 ∧
      s1.nm = Function.update (Function.update s.nm (b.degHBase + u) (degU + 1))
        (b.degHBase + v) (degV + 1) := by sorry
