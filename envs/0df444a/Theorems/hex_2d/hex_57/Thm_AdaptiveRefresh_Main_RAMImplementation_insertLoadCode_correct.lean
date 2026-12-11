-- Prove2me | Theorems.hex_2d.hex_57.Thm_AdaptiveRefresh_Main_RAMImplementation_insertLoadCode_correct
-- name    : AdaptiveRefresh.Main.RAMImplementation.insertLoadCode_correct
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:28:25.891112+00:00
-- url     : https://prove2.me/theorems/2d570a91-c670-54ed-a97f-415be38ec352
-- title:
--   insertLoadCode_correct
-- statement:
--   The insertion header reads the selected original edge, its endpoints, and the next packed slot.

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState
import Definitions.hex_e7.hex_0a.Def_AdaptiveRefresh_Main_RAMScanCode
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.insertLoadCode_correct (b : SampledBases) (s : ArithmeticState)
    (idx eid u v : ℕ) (hpc : s.pc = 0) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h20 : s.nr 20 = idx)
    (h107 : s.nr 107 = b.edgeIdBase) (h108 : s.nr 108 = b.edgeUBase) (h109 : s.nr 109 = b.edgeVBase)
    (heid : s.nm (b.edgeIdBase + idx) = eid)
    (hu : s.nm (b.edgeUBase + idx) = u)
    (hv : s.nm (b.edgeVBase + idx) = v) :
    ∃ s1, (arithmeticStep insertLoadCode)^[11] s = s1 ∧
      s1.pc = 11 ∧ s1.halted = false ∧ s1.nm = s.nm ∧ s1.rm = s.rm ∧ s1.rr = s.rr ∧
      (∀ r < 20, s1.nr r = s.nr r) ∧ (∀ r, 40 ≤ r → s1.nr r = s.nr r) ∧
      s1.nr 20 = idx ∧ s1.nr 21 = s.nm 0 ∧ s1.nr 22 = u ∧ s1.nr 23 = v ∧
      s1.nr 24 = 1 ∧ s1.nr 27 = eid := by sorry
