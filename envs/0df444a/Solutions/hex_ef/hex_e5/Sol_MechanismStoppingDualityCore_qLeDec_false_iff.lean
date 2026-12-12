-- Prove2me | solution 1 for MechanismStoppingDualityCore.qLeDec_false_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:04:05.476386+00:00
-- url     : https://prove2.me/submissions/16398bc6-fcc2-4818-99f7-13070e7e8980

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution (a b : RatQ) : qLeDec a b = false ↔ qLt b a := by
  simp [qLeDec, qLt]
