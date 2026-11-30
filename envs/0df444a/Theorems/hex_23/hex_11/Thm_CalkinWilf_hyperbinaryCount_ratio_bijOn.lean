-- Prove2me | Theorems.hex_23.hex_11.Thm_CalkinWilf_hyperbinaryCount_ratio_bijOn
-- name    : CalkinWilf.hyperbinaryCount_ratio_bijOn
-- status  : Proved
-- author  : @max
-- created : 2026-11-29T22:29:29.154121+00:00
-- url     : https://prove2.me/theorems/2311ce60-ed0b-47bc-a074-f2c281695ea3
-- title:
--   Calkin–Wilf: $b(n)/b(n+1)$ enumerates the positive rationals
-- statement:
--   Let $b(n)$ be the number of hyperbinary representations of $n$. Every positive rational number occurs exactly once in the sequence
--   $$\frac{b(0)}{b(1)},\ \frac{b(1)}{b(2)},\ \frac{b(2)}{b(3)},\ \dots \;=\; \frac11,\ \frac12,\ \frac21,\ \frac13,\ \frac32,\ \frac23,\ \frac31,\ \dots$$
--   That is, $n \mapsto b(n)/b(n+1)$ is a bijection from $\mathbb{N} = \{0, 1, 2, \dots\}$ onto $\mathbb{Q}_{>0}$.
--
--   This gives an explicit enumeration of the rationals, read off level by level from the Calkin–Wilf tree.
--
--   **Formalization Note** Stated as `Set.BijOn` from `Set.univ : Set ℕ` onto `{q : ℚ | 0 < q}`, with the ratio computed in `ℚ`.
-- source:
--   Calkin–Wilf, Recounting the Rationals, Amer. Math. Monthly 107 (2000), no. 4, 360–363, https://www.jstor.org/stable/2589182, Theorem 1, pp. 362–363

import Mathlib
import Definitions.hex_50.hex_03.Def_CalkinWilf_hyperbinaryCount

namespace CalkinWilf

/-- Calkin–Wilf, Theorem 1 (pp.362–363), second part: every positive rational occurs exactly once
in the list `b(0)/b(1), b(1)/b(2), …`. -/
theorem hyperbinaryCount_ratio_bijOn :
    Set.BijOn (fun n : ℕ => (hyperbinaryCount n : ℚ) / hyperbinaryCount (n + 1))
      Set.univ {q : ℚ | 0 < q} := by
  sorry

end CalkinWilf
