-- Prove2me | Theorems.hex_05.hex_58.Thm_MindUploadingTheory_external_replay_exactly_once
-- name    : MindUploadingTheory.external_replay_exactly_once
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:53:10.49939+00:00
-- url     : https://prove2.me/theorems/0558b254-6ea3-5d9c-b456-2789157b14b8
-- title:
--   Durable atomic deduplication gives exactly-once effects under retries
-- statement:
--   For any finite retry sequence, the nonrollback external atomic service records precisely the old ledger union the requested IDs. Each previously unseen requested ID causes exactly one new effect, regardless of duplicate requests, and every previously seen ID causes none. This includes completion for every ID actually retried; it does not assert network delivery or recovery of lost replies.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C17. Explicit finite-trace model authorized on 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Definitions.hex_d2.hex_7c.Def_MUT_ConsistentSnapshots

namespace MindUploadingTheory

theorem external_replay_exactly_once {I : Type} [DecidableEq I]
    (seen : Finset I) (counts : I → ℕ) (requests : List I) :
    (mutExternalReplay (seen, counts) requests).1 = seen ∪ requests.toFinset ∧
    ∀ i, (mutExternalReplay (seen, counts) requests).2 i =
      counts i + if i ∈ requests ∧ i ∉ seen then 1 else 0 := by sorry

end MindUploadingTheory
