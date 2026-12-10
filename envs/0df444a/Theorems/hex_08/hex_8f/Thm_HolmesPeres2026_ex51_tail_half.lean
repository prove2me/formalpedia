-- Prove2me | Theorems.hex_08.hex_8f.Thm_HolmesPeres2026_ex51_tail_half
-- name    : HolmesPeres2026.ex51_tail_half
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-10T07:29:38.272424+00:00
-- url     : https://prove2.me/theorems/088f9e69-0841-5f5b-98b9-a8c2fbbea477
-- title:
--   Holmes--Peres §5.1 at $q=1/2$: the three-step cover tail is $5/8$
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **The lazy alternating chain at $q=1/2$.** For the two-state alternating chain lazy-speeded by $q$, Holmes--Peres §5.1 compute the three-step cover tail for requirement $(3,1)$ from state $0$: it equals $1-q+q^3$ (the proved theorem `HolmesPeres2026.ex51_tail`).
--
--   This variation poses the specialization at $q=1/2$:
--
--   $$\mathrm{coverTail}\ (\mathrm{lazy}\ \mathrm{alt}\ \tfrac12)\ 0\ (3,1)\ 3=1-\frac12+\frac18=\frac58.$$
--
--   Specialising a proved formula is the smallest reusable form of the result: the numeric value $5/8$ is what later comparisons (monotonicity in $q$, nondomination) quote. A disproof would be a finite path-sum computation over $\mathrm{Fin}\ 2$ paths of length $3$ giving a different value.
--
--   **Formalization Note.** `coverTail`, `lazy` and `alt` are those of `Definitions.Def_HolmesPeres2026_Defs`; the requirement is `![3, 1]` and the start state is `0`.
--
--   **Why this is a variation.** Why this is a variation. The general-$q$ tail was proved in the December 2026 wave; this poses its $q=1/2$ numeric value as the standalone constant later §5.1 comparisons consume.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   Specialization of HolmesPeres2026.ex51_tail (Proved on Prove2Me, Dec 2026; Holmes--Peres 2026, arXiv:2612.04666, Section 5.1), Definitions.Def_HolmesPeres2026_Defs. Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

namespace HolmesPeres2026

/-- Section 5.1 at $q = 1/2$: the three-step cover tail of the lazy alternating
chain with halving probability is $1 - q + q^3 = 5/8$, the specialization of
`ex51_tail` (Proved). -/
theorem ex51_tail_half : coverTail (lazy alt (1 / 2 : ℝ)) 0 ![3, 1] 3 = 5 / 8 := by sorry

end HolmesPeres2026
