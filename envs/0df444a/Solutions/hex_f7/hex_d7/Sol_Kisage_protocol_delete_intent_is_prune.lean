-- Prove2me | solution 1 for Kisage.protocol_delete_intent_is_prune
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:59:22.206415+00:00
-- url     : https://prove2.me/submissions/11696227-7e36-4ea8-bc2e-e87a81317078

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Definitions.hex_42.hex_6b.Def_Kisage_Protocol
import Theorems.hex_2c.hex_3f.Thm_Kisage_theorem3_conservative_deletion


set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution {s s' : ProtocolState}
    {path : PathID} {actor : ActorID} {value : Value}
    (h : Step s (.intent (.delete path actor value)) s') :
    s.plannedMode = .prune ∧ ∃ inp, s.plannedInput = some inp ∧
      inp.declared = none ∧ PermSet.allows inp.granted permDeleteOwn = true := by
  cases h with
  | intent ex inp hIdle hPlanned hGate hMember hActor hPlan hOwner hInputOwner hObs hInputObs hForeign =>
    have hDel : (planPath inp s.plannedMode).envOp = some (.delete path value) := hPlan
    obtain ⟨hPrune, hUndeclared, hPerm, _⟩ := theorem3_conservative_deletion inp _ _ _ hDel
    exact ⟨hPrune, inp, hPlanned, hUndeclared, hPerm⟩
end Kisage
