-- Prove2me | Theorems.hex_0a.hex_1f.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D3
-- name    : PinwheelDensity.ExactRange.Cover.cover_m5D3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:32:51.08045+00:00
-- url     : https://prove2.me/theorems/0a1f5e82-a967-59e7-be95-b5821cd109e1
-- title:
--   Density domain $\mathcal D^{(5)}_{3}$ (density $\le 13/15$) is schedulable
-- statement:
--   Let $n=3$, $m=5$ and $B=13/15$. The density domain is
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

theorem cover_m5D3 : Covered RatSchedulable ⟨3, 13, 15, false⟩ (fullR 3 1 5) := by sorry

end PinwheelDensity.ExactRange.Cover
