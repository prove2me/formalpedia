-- Prove2me | Theorems.hex_0a.hex_1d.Thm_WeilConjectures_Etale_B7_nonempty_section_of_data
-- name    : WeilConjectures.Etale.B7.nonempty_section_of_data
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:08.625603+00:00
-- url     : https://prove2.me/theorems/0a1dbc04-69b0-5715-9681-85ed953ba052
-- title:
--   A section of an algebra from compatible idempotent decompositions
-- statement:
--   Let $S\to C$ be a ring map and $(\varepsilon_i)$, $(g_i)$ complete families of orthogonal idempotents in $C$ and $S$ indexed by the same finite set. Assume that for every $i$ each $c\,\varepsilon_i$ equals some $s\,\varepsilon_i$ with $s\in S$, and that $s\,\varepsilon_i=0$ implies $g_is=0$. Then there is an $S$-algebra map $C\to S$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Polynomial TensorProduct
universe u
variable {S T : Type*} [CommRing S] [CommRing T] [Algebra S T]

theorem WeilConjectures.Etale.B7.nonempty_section_of_data {S C ι : Type*} [CommRing S] [CommRing C] [Algebra S C]
    [Fintype ι] (ε : ι → C) (hε : CompleteOrthogonalIdempotents ε) (g : ι → S)
    (hg : CompleteOrthogonalIdempotents g)
    (hsurj : ∀ i (c : C), ∃ s : S, algebraMap S C s * ε i = c * ε i)
    (hker : ∀ i (s : S), algebraMap S C s * ε i = 0 → g i * s = 0) :
    Nonempty (C →ₐ[S] S) := by sorry
