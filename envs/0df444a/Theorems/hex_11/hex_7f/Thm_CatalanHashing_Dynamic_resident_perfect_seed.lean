-- Prove2me | Theorems.hex_11.hex_7f.Thm_CatalanHashing_Dynamic_resident_perfect_seed
-- name    : CatalanHashing.Dynamic.resident_perfect_seed
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T14:36:55.321966+00:00
-- url     : https://prove2.me/theorems/117f998f-ba78-5332-b54e-470b2094dc34
-- title:
--   A one-word seed distinguishes all keys in a fixed resident snapshot
-- statement:
--   For a set of s resident keys of at most n words over a w-bit alphabet, if w is positive and s²n < 2^w, there is a single word-sized seed for which the polynomial fingerprints of all resident keys are distinct. The seed chosen at rebuild has this property.
-- source:
--   An alternative resident-deletion encoding for the window construction in Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, §8.2, https://arxiv.org/html/2611.05235v1#S8.SS2 . The deterministic polynomial seed selection is an additional argument.

import Definitions.hex_79.hex_0f.Def_CatalanHashing_Dynamic_ResidentSeed

namespace CatalanHashing.Dynamic
open ResidentSeed

/-- One word selects collision-free fingerprints for any fixed resident set whose
number of ordered pairs times the maximum key length is smaller than the field. -/
theorem resident_perfect_seed {w n : ℕ} (hw : 0 < w) (s : Finset (Key w))
    (len : ∀ k ∈ s, k.val.length ≤ n) (room : s.card*s.card*n < 2^w) :
    Set.InjOn (fingerprint (seedFor s)) (s : Set (Key w)) := by sorry

end CatalanHashing.Dynamic
