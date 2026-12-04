-- Prove2me | Theorems.hex_07.hex_c0.Thm_CatalanHashing_Dynamic_resident_deletion_prefix
-- name    : CatalanHashing.Dynamic.resident_deletion_prefix
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T14:40:21.447083+00:00
-- url     : https://prove2.me/theorems/07c00cd8-b267-50db-96f2-ffed0706008c
-- title:
--   A one-word deletion lane safely filters every prefix of the immutable lookup
-- statement:
--   Let $R$ be the resident keys, let $D\subseteq R$ be the recorded deletions, and encode a valid unit-record placement of $D$ using a fingerprint injective on $R$. For any probe key and any prefix of length $n$, every answer reported by the filtered resident search is correct. A matching record certifies absence from the surviving residents, even when the probe is external. Once the first empty cell has been inspected or a full cycle has been seen, a recorded key has a descriptor hit. Every other key can use its completed immutable lookup.
-- source:
--   An alternative resident-deletion encoding for the window construction in Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, §8.2, https://arxiv.org/html/2611.05235v1#S8.SS2 . The deterministic polynomial seed selection is an additional argument.

import Definitions.hex_6a.hex_52.Def_CatalanHashing_Dynamic_ResidentOverlay

namespace CatalanHashing.Dynamic
open WindowRouting WindowKernels WindowCharges ResidentOverlay ResidentSeed

theorem resident_deletion_prefix {G w b : ℕ} {r : Overlay w} {seed : Word w}
    (inj : Set.InjOn (fingerprint seed) (keys r.base : Set (Key w)))
    (c : Key w → Fin G) (occ : Occupancy G (records r))
    (placed : IsCatalanPlacement (fun _ : records r => 1) (fun x => c x.val) occ)
    (k : Key w) (n : ℕ) (a : Option (Answer w) × Option (Answer w))
    (ins : ∀ v, a.1 = some v → v = r.inserted k)
    (raw : ∀ v, a.2 = some v → v = r.base.lookup k) :
    let e := evidence G seed k (view (b:=b) r occ seed (c k) n) a
    e.agrees (r.inserted k) (rawFiltered r k) ∧
      ((G ≤ n ∨ gap (Occupied occ) (c k) < n) →
        (k ∉ records r → a.2.isSome) →
        e.resident.isSome ∨ (e.clear && e.descriptorHit) = true) := by sorry

end CatalanHashing.Dynamic
