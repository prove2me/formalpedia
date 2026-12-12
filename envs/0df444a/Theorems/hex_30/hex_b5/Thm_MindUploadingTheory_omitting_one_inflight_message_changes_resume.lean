-- Prove2me | Theorems.hex_30.hex_b5.Thm_MindUploadingTheory_omitting_one_inflight_message_changes_resume
-- name    : MindUploadingTheory.omitting_one_inflight_message_changes_resume
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:52:48.602706+00:00
-- url     : https://prove2.me/theorems/30b5b01a-ae1c-5408-86a9-2860936c0f74
-- title:
--   Omitting one in-flight message invalidates a resume state
-- statement:
--   In the concrete one-message example, the pending set after sending the unit message is the singleton set. A readout of that pending-message membership returns one for this set and zero for an empty restored channel. Thus omitting the pending message changes the specified output. The statement does not define message consumption or a state transition after the readout.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C17. Explicit finite-trace model authorized on 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Definitions.hex_d2.hex_7c.Def_MUT_ConsistentSnapshots

namespace MindUploadingTheory

theorem omitting_one_inflight_message_changes_resume :
    let resume : Finset Unit → ℕ := fun pending => if () ∈ pending then 1 else 0
    mutPendingMessages (fun a : MUTMessageAction Unit => a) [.send ()] = {()} ∧
    resume (mutPendingMessages (fun a : MUTMessageAction Unit => a) [.send ()]) = 1 ∧
    resume ∅ = 0 := by sorry

end MindUploadingTheory
