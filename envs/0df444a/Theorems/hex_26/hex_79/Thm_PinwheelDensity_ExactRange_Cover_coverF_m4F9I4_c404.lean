-- Prove2me | Theorems.hex_26.hex_79.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I4_c404
-- name    : PinwheelDensity.ExactRange.Cover.coverF_m4F9I4_c404
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:29:25.132492+00:00
-- url     : https://prove2.me/theorems/2679af2a-aae3-5dd2-af3d-a855eb6e13d6
-- title:
--   nine-task fold domain for $(m,B)=(4,17/20)$ — piece m4F9I4_c404
-- statement:
--   Let $B=17/20$, $m=4$, and let $R$ be the region of the statement (coordinatewise bounds within $(0,1/m]$). Every sorted density vector $d\in R$ with $d_1\ge\dots\ge d_9>0$ satisfying
--   $$
--   \sum_{i=1}^{8} d_i\le B\qquad\text{and}\qquad\sum_{i=1}^{9}d_i\le B+\tfrac12 d_1
--   $$
--   has RatSchedulable reciprocals.
--
--   These two conditions hold for every instance obtained by one fold of a ten-task instance of potential at most $B$: the potential does not increase, and the density is at most $B$ plus half the folded density. This statement is one piece of the nine-task covering behind the guarantee $S(m,B)$.
--
--   **Formalization Note** `Covered S ⟨9, Bn, Bd, true⟩ R` (the potential domain), where $S(r)$ = "if $\sum_i 1/r_i\le B+\tfrac12(1/r_1)$ then $r$ is RatSchedulable".
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3, Lemmas 5–6 and 11–12 (domain covering by periodic schedules); Arisan (paper 387), Theorems 1.2–1.3, Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

theorem coverF_m4F9I4_c404 :
    Covered (fun r : List ℚ => (r.map fun x => 1 / x).sum ≤ ((17 : ℕ) : ℚ) / ((20 : ℕ) : ℚ) + (r.map fun x => 1 / x).headD 0 / 2 → RatSchedulable r)
    ⟨9, 17, 20, true⟩
    [(⟨239, 1600, true⟩, ⟨3, 20, true⟩), (⟨43, 372, true⟩, ⟨4, 31, false⟩), (⟨3, 26, true⟩, ⟨1, 4, false⟩), (⟨5, 46, true⟩, ⟨1, 4, false⟩), (⟨33, 365, true⟩, ⟨5, 49, true⟩), (⟨29, 360, true⟩, ⟨7, 72, false⟩), (⟨3, 38, true⟩, ⟨1, 4, false⟩), (⟨11, 144, true⟩, ⟨1, 4, false⟩), (⟨1, 15, true⟩, ⟨5, 59, false⟩)] := by sorry

end PinwheelDensity.ExactRange.Cover
