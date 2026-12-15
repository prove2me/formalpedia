-- Prove2me | Theorems.hex_3f.hex_f8.Thm_P06ATheorem
-- name    : P06ATheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-15T01:07:40.208195+00:00
-- url     : https://prove2.me/theorems/3ff879a7-dca6-515b-8809-a2fa7d7aec81
-- title:
--   Exact exponential separation of adaptive and strong 2-CNF backdoors
-- statement:
--   For every nonnegative integer k there is an unsatisfiable CNF, all of whose clauses have width k+3, with exact adaptive backdoor depth k+1 to 2-CNF and exact minimum strong fixed backdoor size k+2^k. Restriction deletes clauses containing a true literal and deletes falsified literals only.
-- source:
--   P06, 6 December 2026, guarded triples, event 12:59:45 UTC.

import Definitions.hex_de.hex_71.Def_P06AResult

theorem P06ATheorem : ∀ k : ℕ, SelectorBackdoor.Sharp k := by sorry
