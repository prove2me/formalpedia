-- Prove2me | Theorems.hex_3e.hex_09.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D5
-- name    : PinwheelDensity.ExactRange.Cover.cover_m5D5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:32:50.913568+00:00
-- url     : https://prove2.me/theorems/3e09c1e3-881c-576c-80de-b9d16a47ece4
-- title:
--   Density domain $\mathcal D^{(5)}_{5}$ (density $\le 13/15$) is schedulable
-- statement:
--   Let $n=5$, $m=5$ and $B=13/15$. The density domain is
--   $$
--   \mathcal D=\Big\{d\in\mathbb Q^{n}:\ \tfrac1m\ \ge d_1\ge d_2\ge\dots\ge d_n>0,\ \ \sum_{i=1}^n d_i\le B\Big\}.
--   $$
--   Every $d\in\mathcal D$ is the density vector of a schedulable instance: the rational periods $(1/d_1,\dots,1/d_n)$ are RatSchedulable.
--
--   This is the dimension-$5$ density-domain claim of the domain-covering proof that density $B$ suffices for minimum period $m$: real-valued instances of dimension $n$, with all periods at least $m$ and density at most $B$, are schedulable. It is proved by a finite family of cyclic words. Each word dominates a box of density vectors, and a coverage tree shows that the boxes cover $\mathcal D$.
--
--   **Formalization Note** `Covered RatSchedulable D (fullR n 1 m)` quantifies over sorted lists of positive rationals in the domain $D$ (density bound $B$, not the potential) with every entry in $(0,1/m]$.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3, Lemma 5 and Lemma 11 (density domains, domination by periodic schedules); Arisan (paper 387), Theorems 1.2–1.3

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

theorem cover_m5D5 : Covered RatSchedulable ⟨5, 13, 15, false⟩ (fullR 5 1 5) := by sorry

end PinwheelDensity.ExactRange.Cover
