-- Prove2me | Theorems.hex_36.hex_91.Thm_CatalanHashing_Dynamic_descriptor_probe_comparison
-- name    : CatalanHashing.Dynamic.descriptor_probe_comparison
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T14:24:09.920744+00:00
-- url     : https://prove2.me/theorems/369129bf-e2b2-5707-a8e7-18665c7cf36a
-- title:
--   A deletion-table probe is dominated by its augmented unit-item run
-- statement:
--   Let $S$ be a finite set of deleted resident keys, $k$ an arbitrary probe key, and $G>0$ the number of cyclic slots. Suppose $|S\cup\{k\}|<G$. Hash all keys with the same fixed function. In every valid unit-record linear-probing placement of $S$, the distance from the home of $k$ to the first empty cell is the same number $D$. For the simple Catalan table of unit items on $S\cup\{k\}$ let $W$ be the length of the occupied run containing that home. Then
--   $$D\le W.$$
--   The compared set contains a single copy of $k$ even if its deletion record already exists. A lookup or insertion needs at most $D+1$ cell inspections including the terminating cell.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, arXiv:2611.05235v1, §§4, 7.2 and 8.1–8.2, in particular the deletion-table scans and Lemma 8.3. https://arxiv.org/html/2611.05235v1#S8.SS2

import Definitions.hex_91.hex_8d.Def_CatalanHashing_Dynamic_WindowCharges

namespace CatalanHashing.Dynamic
open WindowCharges

/-- The unit-record first-empty offset is independent of insertion order and
is bounded by the run containing the probe in the augmented simple table. -/
theorem descriptor_probe_comparison {w G : ℕ} [NeZero G] (ds : Finset (Key w)) (k : Key w)
    (ω : Omega w) (room : (insert k ds).card < G) :
    descriptorDistance G ds k ω ≤ descriptorRun G ds k ω ∧
    ∀ occ : Occupancy G ds, IsCatalanPlacement (fun _ : ds => 1)
      (fun x => canonical G (ω (0,x.val))) occ →
      gap (Occupied occ) (canonical G (ω (0,k))) = descriptorDistance G ds k ω := by sorry

end CatalanHashing.Dynamic
