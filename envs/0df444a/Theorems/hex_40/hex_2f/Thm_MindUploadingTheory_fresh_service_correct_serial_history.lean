-- Prove2me | Theorems.hex_40.hex_2f.Thm_MindUploadingTheory_fresh_service_correct_serial_history
-- name    : MindUploadingTheory.fresh_service_correct_serial_history
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:57:25.671868+00:00
-- url     : https://prove2.me/theorems/402ffa35-02f0-5792-ad7b-56f44a22f745
-- title:
--   Freshness yields one serial reference execution
-- statement:
--   For every finite adversarial request sequence, including arbitrary stale versions and retries, accepted requests form one exact execution of the declared reference transition. The service's final secret state and emitted outputs match that execution. Accepted epochs are exactly a contiguous strictly increasing range, hence no epoch authorizes two accepted commits. The theorem prevents two accepted successors of one protected version; it does not prevent offline copying of an attacker-readable state or count arbitrary computations performed elsewhere.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C23. Explicit trusted-service model authorized on 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Definitions.hex_62.hex_cf.Def_MUT_FreshExecution
open scoped BigOperators

namespace MindUploadingTheory

theorem fresh_service_correct_serial_history {S I O : Type}
    (F : S → I → S × O) (epoch : ℕ) (s : S) (requests : List (ℕ × I)) :
    let accepted := mutFreshInputs epoch requests
    let result := mutFreshRun F (epoch, s) requests
    let reference := mutReferenceRun F s accepted
    result.1.1 = epoch + accepted.length ∧
    result.1.2 = reference.1 ∧
    result.2.filterMap (fun reply => reply.map Prod.fst) =
      List.range' epoch accepted.length ∧
    result.2.filterMap (fun reply => reply.map Prod.snd) = reference.2 ∧
    (result.2.filterMap (fun reply => reply.map Prod.fst)).Nodup := by sorry

end MindUploadingTheory
