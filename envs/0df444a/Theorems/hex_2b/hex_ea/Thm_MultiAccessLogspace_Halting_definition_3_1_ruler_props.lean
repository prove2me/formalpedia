-- Prove2me | Theorems.hex_2b.hex_ea.Thm_MultiAccessLogspace_Halting_definition_3_1_ruler_props
-- name    : MultiAccessLogspace.Halting.definition_3_1_ruler_props
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:28:04.575126+00:00
-- url     : https://prove2.me/theorems/2bea1a6d-2b9e-417a-8cb7-faa81a4a2ae6
-- title:
--   The $(d,b)$-ruler has length $b^d-1$ and is a hyporuler and a hyperruler
-- statement:
--   This connects the ruler of Definition 3.1 with the two relaxations of Section 3. For $b\ge1$ and $d\ge0$, the $(d,b)$-ruler $\vec r_{d,b}$ satisfies:
--
--   1. $|\vec r_{d,b}|=b^d-1$;
--   2. $\vec r_{d,b}$ is a $(d,b)$-hyporuler (Definition 3.2, with the maximal number $t=b$ of blocks);
--   3. $\vec r_{d,b}$ is a $(d,b)$-hyperruler (Definition 3.6, with an empty tail $\vec z$).
--
--   The source introduces hyporulers and hyperrulers as notions "bounded by" the ruler sequence. This theorem makes precise that the exact ruler is an instance of both. Item 1 shows that the length bound $N\le b^d-1$ of Lemma 3.5 is attained by the ruler.
--
--   **Formalization Note** `ruler b d` is the platform definition `MAH_Ruler`; hyporulers and hyperrulers are the mission's `IsHyporuler` and `IsHyperruler`.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 3, Definitions 3.1, 3.2, 3.6 and Lemma 3.5 (PDF pp. 5-7): "Intuitively, the intention is that these numbers will approximate the ruler sequence ... they are in some sense 'bounded by' the ruler sequence"

import Mathlib
import Definitions.hex_3a.hex_7e.Def_MAH_Ruler
import Definitions.hex_e3.hex_72.Def_MultiAccessLogspace_Halting_Rulers

namespace MultiAccessLogspace.Halting

theorem definition_3_1_ruler_props (b d : ℕ) (hb : 1 ≤ b) :
    (ruler b d).length = b ^ d - 1 ∧ IsHyporuler b d (ruler b d) ∧ IsHyperruler b d (ruler b d) := by sorry

end MultiAccessLogspace.Halting
