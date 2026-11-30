-- Prove2me | solution 1 for Kisage.creation_witness_requires_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:07:55.619786+00:00
-- url     : https://prove2.me/submissions/f7e0abf7-5dd3-4fc9-8d07-8c81fefbca6c

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution {s s' : ProtocolState} {lbl : StepLabel}
    (h : Step s lbl s') (actor : ActorID)
    (hNew : s'.createdSessionWitness = some actor)
    (hChanged : s.createdSessionWitness ≠ some actor) :
    ∃ path target, lbl = .providerApply (.create path actor target) ∧
      s.visibleEnv = .absent ∧ s'.visibleEnv = .presentLeaf target := by
  cases h <;> simp_all
  rename_i ex hActive hNotApplied hIntent hExpected hGate
  cases ex <;> simp_all [EnvExecution.isCreate, EnvExecution.actor, EnvExecution.expected, EnvExecution.result]
end Kisage
