-- Prove2me | Theorems.hex_28.hex_13.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D9p5b_c65
-- name    : PinwheelDensity.ExactRange.Cover.cover_m5D9p5b_c65
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:11:38.24554+00:00
-- url     : https://prove2.me/theorems/28137b01-142d-41cf-aada-17341aac1307
-- title:
--   density domain $\mathcal D^{(5)}_{9}$, density $\le 13/15$ — piece m5D9p5b_c65
-- statement:
--   Let $n=9$, $m=5$, $B=13/15$, and let $R$ be the region of the statement (lower and upper bounds for each coordinate, all within $(0,1/m]$). Every sorted density vector $d$ with
--   $$
--   d_1\ge d_2\ge\dots\ge d_n>0,\qquad \sum_{i=1}^n d_i\le B,\qquad d\in R,
--   $$
--   has RatSchedulable reciprocals $(1/d_1,\dots,1/d_n)$.
--
--   This is one piece of the covering of the density domain $\mathcal D^{(m)}_n$ by finitely many periodic schedules. That covering shows that real-valued instances of dimension $n$ with all periods at least $m$ and density at most $B$ are schedulable (the density-domain lemmas of resource 885, Lemmas 5 and 11, for these parameters).
--
--   **Formalization Note** `Covered RatSchedulable ⟨n, Bn, Bd, false⟩ R`.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3, Lemmas 5–6 and 11–12 (domain covering by periodic schedules); Arisan (paper 387), Theorems 1.2–1.3, Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

theorem cover_m5D9p5b_c65 :
    Covered RatSchedulable
    ⟨9, 13, 15, false⟩
    [(⟨133, 800, true⟩, ⟨267, 1600, false⟩), (⟨5, 42, true⟩, ⟨1, 5, false⟩), (⟨41, 415, true⟩, ⟨1, 5, false⟩), (⟨49, 396, true⟩, ⟨1, 5, false⟩), (⟨2, 21, true⟩, ⟨1, 5, false⟩), (⟨1, 11, false⟩, ⟨1, 9, true⟩), (⟨0, 1, true⟩, ⟨1, 15, true⟩), (⟨1, 80, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 19, true⟩)] := by sorry

end PinwheelDensity.ExactRange.Cover
