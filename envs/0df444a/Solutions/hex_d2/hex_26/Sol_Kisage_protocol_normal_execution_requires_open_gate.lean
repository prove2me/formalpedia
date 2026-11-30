-- Prove2me | solution 1 for Kisage.protocol_normal_execution_requires_open_gate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:02:04.616867+00:00
-- url     : https://prove2.me/submissions/36b84493-352a-4536-bdc0-061aeda99e1f

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution {s s' : ProtocolState} {lbl : StepLabel}
    (h : Step s lbl s') (hNormal : lbl.isNormalExecution = true) : s.gate.blocked = false := by
  cases h <;> simp_all [StepLabel.isNormalExecution]
end Kisage
