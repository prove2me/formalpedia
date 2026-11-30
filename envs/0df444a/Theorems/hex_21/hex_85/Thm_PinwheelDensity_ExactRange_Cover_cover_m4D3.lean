-- Prove2me | Theorems.hex_21.hex_85.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D3
-- name    : PinwheelDensity.ExactRange.Cover.cover_m4D3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:30:50.609688+00:00
-- url     : https://prove2.me/theorems/2185d297-b1b5-5a8e-8ce9-d853f0268439
-- title:
--   Density domain $\mathcal D^{(4)}_{3}$ (density $\le 17/20$) is schedulable
-- statement:
--   Let $n=3$, $m=4$ and $B=17/20$. The density domain is
--   $$
--   \mathcal D=\Big\{d\in\mathbb Q^{n}:\ \tfrac1m\ \ge d_1\ge d_2\ge\dots\ge d_n>0,\ \ \sum_{i=1}^n d_i\le B\Big\}.
--   $$
--   Every $d\in\mathcal D$ is the density vector of a schedulable instance: the rational periods $(1/d_1,\dots,1/d_n)$ are RatSchedulable.
--
--   This is the dimension-$3$ density-domain claim of the domain-covering proof that density $B$ suffices for minimum period $m$: real-valued instances of dimension $n$, with all periods at least $m$ and density at most $B$, are schedulable. It is proved by a finite family of cyclic words. Each word dominates a box of density vectors, and a coverage tree shows that the boxes cover $\mathcal D$.
--
--   **Formalization Note** `Covered RatSchedulable D (fullR n 1 m)` quantifies over sorted lists of positive rationals in the domain $D$ (density bound $B$, not the potential) with every entry in $(0,1/m]$.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3, Lemma 5 and Lemma 11 (density domains, domination by periodic schedules); Arisan (paper 387), Theorems 1.2–1.3

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

theorem cover_m4D3 : Covered RatSchedulable ⟨3, 17, 20, false⟩ (fullR 3 1 4) := by sorry

end PinwheelDensity.ExactRange.Cover
