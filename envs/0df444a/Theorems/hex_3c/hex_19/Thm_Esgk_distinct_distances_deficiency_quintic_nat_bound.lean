-- Prove2me | Theorems.hex_3c.hex_19.Thm_Esgk_distinct_distances_deficiency_quintic_nat_bound
-- name    : Esgk.distinct_distances_deficiency_quintic_nat_bound
-- status  : Proved
-- author  : @mysticflounder
-- created : 2026-09-14T02:15:30.13066+00:00
-- url     : https://prove2.me/theorems/3c1999fc-e339-4c5d-b20b-cedc4f040734
-- title:
--   Natural quintic bound for the distinct-distance deficiency
-- statement:
--   Let $P$ be an injectively indexed set of $n$ planar points in general position and let $D(P)$ be its number of distinct distances. There are an absolute positive integer $A$ and a threshold $N$ such that, whenever $n\ge N$, there is a natural deficiency $\sigma$ satisfying
--
--   $$
--   (n-1)+\sigma=3D(P)
--   $$
--
--   and
--
--   $$
--   n\le A(\sigma+1)^5.
--   $$
--
--   The same $A,N$ work for every qualifying configuration. This is the exact natural-number endpoint consumed by the real fifth-root wrapper.
-- source:
--   Consolidated argument for a fifth-root additive bound (dated 2026-08-25; revision 2026-09-13; Git revision 8a4c11ac6083f1c5e354b1a2556eae086f4b3ee5; file SHA-256 af6ee6023fe1ff3730b492ea3756d240818df46a877abe3b7ac1153fc7c0245c); Sections 2 and 16.3.

/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/

import Definitions.hex_52.hex_83.Def_Esgk_Foundation

open EuclideanGeometry Filter

namespace Esgk

/-- The exact natural deficiency satisfies a uniform quintic bound. -/
theorem distinct_distances_deficiency_quintic_nat_bound :
    ∃ A : ℕ, 0 < A ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ p : Config n,
          Function.Injective p →
          InGeneralPosition (Config.toFinset p) →
          ∃ σ : ℕ,
            (n - 1) + σ = 3 * distinctDistances (Config.toFinset p) ∧
            n ≤ A * (σ + 1) ^ 5 := by
  sorry

end Esgk
