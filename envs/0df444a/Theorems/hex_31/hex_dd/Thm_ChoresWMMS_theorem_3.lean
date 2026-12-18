-- Prove2me | Theorems.hex_31.hex_dd.Thm_ChoresWMMS_theorem_3
-- name    : ChoresWMMS.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:42.263863+00:00
-- url     : https://prove2.me/theorems/31dddf81-e910-5c6b-969e-deb68c33434e
-- title:
--   Theorem 3 — Algorithm 1 is 3-WMMS on canonical instances
-- statement:
--   For every canonical instance, Algorithm 1 has a run, and every run (any tie-breaking among the remaining ties) allocates every item and returns a 3-WMMS allocation.
--
--   Differences from the source:
--   - encoding: 'Algorithm 1 returns a 3-WMMS allocation' → a run exists, and every run allocates every item (own e = some (A e)) with A 3-WMMS; reason: arbitrary tie-breaks are universally quantified; existence of a run excludes a vacuous statement
-- source:
--   arXiv:2510.06581v2, Theorem 3, p. 8 (proof pp. 9-15)

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

/-- Theorem 3 (arXiv:2510.06581v2, p. 8): for every canonical instance, Algorithm 1 has a run,
and every run (any tie-breaking) allocates every item and returns a 3-WMMS allocation. -/
theorem theorem_3 {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) :
    (∃ own, IsAlgorithm1Run I own) ∧
    ∀ own, IsAlgorithm1Run I own →
      ∃ A : Fin m → Fin n, (∀ e, own e = some (A e)) ∧ IsApproxWMMS I 3 A := by sorry

end ChoresWMMS
