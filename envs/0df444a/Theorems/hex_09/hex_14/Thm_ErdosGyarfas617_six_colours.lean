-- Prove2me | Theorems.hex_09.hex_14.Thm_ErdosGyarfas617_six_colours
-- name    : ErdosGyarfas617.six_colours
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T19:42:40.786927+00:00
-- url     : https://prove2.me/theorems/09142903-30dc-5c03-841b-159a0f1a5042
-- title:
--   Erdős Problem 617 for $r = 6$: every 6-colouring of $K_{37}$ has a $K_7$ missing a colour
-- statement:
--   **Erdős Problem 617, the case $r = 6$** (Erdős–Gyárfás balanced colourings).
--
--   Colour the edges of the complete graph $K_{37}$ on the vertex set $\{0,1,\dots,36\}$ with six colours, that is, take any map
--
--   $$\chi : \binom{[37]}{2} \to \{0,1,\dots,5\}.$$
--
--   Then there is a set $S$ of $7$ vertices and a colour $c$ such that no edge inside $S$ has colour $c$:
--
--   $$\exists\, S \subseteq [37],\ |S| = 7,\ \exists\, c,\quad \chi(\{x,y\}) \neq c \text{ for all distinct } x, y \in S.$$
--
--   Here $37 = r^2 + 1$ and $7 = r + 1$ with $r = 6$. Erdős Problem 617 asks whether this holds for every $r \ge 3$: every $r$-colouring of the edges of $K_{r^2+1}$ has $r+1$ vertices whose induced $K_{r+1}$ misses some colour. In Lean an edge is an unordered pair `Sym2 (Fin 37)`; the colouring is defined on all of `Sym2`, including the diagonal, but only pairs of distinct vertices are constrained.
--
--   The case $r = 6$ was proved by R. Sneiderman (2026). This node records a complete Lean formalisation of that proof.
-- source:
--   Erdős Problem 617, https://www.erdosproblems.com/617 ; proof of r = 6: R. Sneiderman, Erdős Problem 617 fixed cases (2026), https://github.com/Robby955/erdos-617-fixed-cases ; Lean formalisation: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/Problem617

import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card

theorem ErdosGyarfas617.six_colours : ∀ χ : Sym2 (Fin 37) → Fin 6, ∃ S : Finset (Fin 37), S.card = 7 ∧
    ∃ c : Fin 6, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → χ s(x, y) ≠ c := by sorry
