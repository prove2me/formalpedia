-- Prove2me | Theorems.hex_27.hex_19.Thm_PinwheelDensity_ExactRange_Cover_coverF_m5F9s0
-- name    : PinwheelDensity.ExactRange.Cover.coverF_m5F9s0
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:35:23.604316+00:00
-- url     : https://prove2.me/theorems/271946a6-cbba-4ab0-bd16-f27f8a0d4648
-- title:
--   Nine-task fold domain for $(m,B)=(5,13/15)$, slice m5F9s0
-- statement:
--   Let $B=13/15$ and $m=5$. Consider sorted density vectors $d\in\mathbb Q^{9}$ with $d_1\ge\dots\ge d_9>0$ in the region $R$ (coordinatewise bounds; here $d_1$ is restricted to the slice of the region and all entries are at most $1/m$) satisfying both
--   $$
--   \sum_{i=1}^{8} d_i\le B\qquad\text{and}\qquad \sum_{i=1}^{9} d_i\le B+\tfrac12 d_1 .
--   $$
--   Every such vector is schedulable: the periods $(1/d_1,\dots,1/d_9)$ are RatSchedulable.
--
--   The two conditions describe the instances reached by folding the two smallest tasks of a ten-task instance of potential at most $B$: the folded task has density $2d_{10}'$ with $d_{10}'\le d_9'$, the potential does not increase, and the density of the folded instance is at most $B$ plus half of the folded density, hence at most $B+d_1/2$. This slice is one piece of the nine-task fold domain in the domain-covering proof that density $B$ suffices for minimum period $m$.
--
--   **Formalization Note** The statement is `Covered S ⟨9, B, true⟩ R` (the potential domain intersected with the region $R$) for the property $S(r)$ = "if the densities $1/r_i$ satisfy $\sum_i d_i\le B+d_1/2$ then $r$ is RatSchedulable". Here $d_1$ is `headD 0` of the density list.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Appendix A proof of Lemma 12 (one fold from ten tasks to a nine-task potential domain) and Section 3, Lemma 6 (potential domains); Arisan (paper 387), Theorems 1.2–1.3

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

theorem coverF_m5F9s0 :
    Covered (fun r : List ℚ => (r.map fun x => 1 / x).sum ≤ ((13 : ℕ) : ℚ) / ((15 : ℕ) : ℚ) + (r.map fun x => 1 / x).headD 0 / 2 → RatSchedulable r)
    ⟨9, 13, 15, true⟩
    [(⟨0, 1, true⟩, ⟨1, 10, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩)] := by sorry

end PinwheelDensity.ExactRange.Cover
