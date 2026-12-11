-- Prove2me | Theorems.hex_46.hex_d8.Thm_AdaptiveRefresh_Main_RAMImplementation_insertWriteOutCode_correct
-- name    : AdaptiveRefresh.Main.RAMImplementation.insertWriteOutCode_correct
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:29:03.453174+00:00
-- url     : https://prove2.me/theorems/46d84809-2904-557e-a7db-3c675437c224
-- title:
--   insertWriteOutCode_correct
-- statement:
--   The insertion code records the packed sampled edge, its identifier and endpoints, and the slot-to-edge mapping.

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState
import Definitions.hex_e7.hex_0a.Def_AdaptiveRefresh_Main_RAMScanCode
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.insertWriteOutCode_correct (b : SampledBases) (s : ArithmeticState)
    (idx k eid u v : ℕ) (wNew : ℝ) (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0)
    (h101 : s.nr 101 = b.slotIdxBase) (h102 : s.nr 102 = b.hSlot1Base)
    (h20 : s.nr 20 = idx) (h21 : s.nr 21 = k) (h22 : s.nr 22 = u) (h23 : s.nr 23 = v)
    (h24 : s.nr 24 = 1) (h27 : s.nr 27 = eid) (hrr20 : s.rr 20 = wNew) :
    ∃ s1, (arithmeticStep insertWriteOutCode)^[17] s = s1 ∧
      s1.pc = 17 ∧ s1.halted = false ∧ s1.rr = s.rr ∧
      (∀ r < 20, s1.nr r = s.nr r) ∧ (∀ r, 40 ≤ r → s1.nr r = s.nr r) ∧
      s1.nr 20 = idx ∧ s1.nr 22 = u ∧ s1.nr 23 = v ∧ s1.nr 24 = 1 ∧
      s1.rm = Function.update s.rm k wNew ∧
      s1.nm = Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update s.nm 0 (k + 1)) (b.slotIdxBase + k) idx) (b.hSlot1Base + idx) (k + 1))
        (3 * k + 1) eid) (3 * k + 2) u) (3 * k + 3) v := by sorry
