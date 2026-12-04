-- Prove2me | Theorems.hex_08.hex_6e.Thm_CatalanHashing_Dynamic_resident_fingerprint_collisions
-- name    : CatalanHashing.Dynamic.resident_fingerprint_collisions
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T13:34:50.35953+00:00
-- url     : https://prove2.me/theorems/086e0dda-aa10-57ac-88fd-222e812a9c1f
-- title:
--   Collision probability for the resident keys of a graveyard window
-- statement:
--   Fix at most $N$ distinct resident keys before sampling the random oracle, with $N\ge1$. Assign each key the integer part of $N^4$ times its independent uniform fingerprint coordinate. The event that two distinct resident keys receive equal fingerprints is measurable, and its probability is at most $N^{-2}$. The right endpoint of the unit interval has its own possible label and measure zero.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, arXiv:2611.05235v1, §§8.1–8.2, in particular the correctness argument preceding Lemma 8.3 and its fingerprint collision estimate. https://arxiv.org/html/2611.05235v1#S8.SS2

import Definitions.hex_40.hex_0d.Def_CatalanHashing_Dynamic_WindowRouting

open MeasureTheory
open scoped ENNReal

namespace CatalanHashing.Dynamic

open WindowRouting

theorem resident_fingerprint_collisions {w : ℕ} (N : ℕ) (hN : 1 ≤ N)
    (s : Finset (Key w)) (hs : s.card ≤ N) :
    MeasurableSet (bad N s) ∧ omegaMeasure w (bad N s) ≤ ENNReal.ofReal (1 / (N : ℝ)^2) := by sorry

end CatalanHashing.Dynamic
