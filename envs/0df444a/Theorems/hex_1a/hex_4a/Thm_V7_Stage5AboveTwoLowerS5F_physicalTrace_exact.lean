-- Prove2me | Theorems.hex_1a.hex_4a.Thm_V7_Stage5AboveTwoLowerS5F_physicalTrace_exact
-- name    : V7.Stage5AboveTwoLowerS5F.physicalTrace_exact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:58:11.942242+00:00
-- url     : https://prove2.me/theorems/1a4a3010-0870-5275-96cb-18411130d54a
-- title:
--   Stage5 Above Two Lower S5 F: physical Trace exact
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the physical Trace exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PhysicalScaling.lean#L101-L110
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PhysicalScaling.lean#L101-L110

import Definitions.hex_3b.hex_b3.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletedTrace
import Definitions.hex_d7.hex_08.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalScaling
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F

theorem V7.Stage5AboveTwoLowerS5F.physicalTrace_exact (x0 : Point d) {L R rT : ℝ}
    (hR : 0 < R) (hrT : 0 < rT) (bar : PairOracle d)
    (trace : List (Observation d)) (hexact : TraceExact bar trace) :
    TraceExact (physicalOracle x0 L R rT bar)
      (physicalTrace x0 L R rT trace) := by sorry
