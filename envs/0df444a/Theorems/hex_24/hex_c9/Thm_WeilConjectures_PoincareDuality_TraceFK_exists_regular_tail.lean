-- Prove2me | Theorems.hex_24.hex_c9.Thm_WeilConjectures_PoincareDuality_TraceFK_exists_regular_tail
-- name    : WeilConjectures.PoincareDuality.TraceFK.exists_regular_tail
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:40.343764+00:00
-- url     : https://prove2.me/theorems/24c9d244-f859-567a-832b-00c1dc60fc80
-- title:
--   Depth drops by at most one modulo a regular element
-- statement:
--   Let $R$ be a noetherian local ring, $M$ a finite module, $x\in\mathfrak m$ an $M$-regular element and $r_1,\dots,r_m$ an $M$-regular sequence in $\mathfrak m$. For every $n$ with $n+1\le m$ there is an $M/xM$-regular sequence of length $n$ in $\mathfrak m$.
-- source:
--   Standard (depth). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Abelian RingTheory.Sequence Submodule IsLocalRing
universe u

theorem WeilConjectures.PoincareDuality.TraceFK.exists_regular_tail {R M : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (x : R) (hx : x ∈ maximalIdeal R) (hreg : IsSMulRegular M x)
    (rs : List R) (hm : ∀ y ∈ rs, y ∈ maximalIdeal R) (hrs : IsRegular M rs)
    (n : ℕ) (hlen : n + 1 ≤ rs.length) :
    ∃ ys : List R, ys.length = n ∧ (∀ y ∈ ys, y ∈ maximalIdeal R) ∧
      IsRegular (QuotSMulTop x M) ys := by sorry
