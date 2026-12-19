-- Prove2me | Theorems.hex_1b.hex_25.Thm_PrimeGaps_screen
-- name    : PrimeGaps.screen
-- status  : Proved
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:46:33.968624+00:00
-- url     : https://prove2.me/theorems/1b253c48-74dd-5948-a1ef-6cd565a589f4
-- title:
--   Congruence screening of non-tuple offsets
-- statement:
--   Let $H$ be admissible and let $F$ be any finite set disjoint from $H$. There exist integers $Q>0,b,L$ for which the forms $Qt+b+h$ ($h\in H$) have no fixed prime divisor, and every $Qt+b+e$ ($e\in F$) is nonprime when $Qt+b\ge L$.
-- source:
--   https://hexagonmath.org/pdf/2612.03963v1#page=4 — Adnan Ahmad, Lemma 6, congruence construction

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
set_option autoImplicit false

theorem PrimeGaps.screen : ∀ {s : Finset ℤ},
  PrimeGaps.Admissible s →
    ∀ (F : Finset ℤ),
      (∀ e ∈ F, e ∉ s) →
        ∃ q b L, 0 < q ∧ PrimeGaps.Clear s q b ∧ ∀ (t : ℤ), L ≤ ↑q * t + b → ∀ e ∈ F, ¬PrimeGaps.ZPrime (↑q * t + b + e) := by sorry
