-- Prove2me | Theorems.hex_36.hex_ba.Thm_WeilConjectures_GaloisCohomology_isZero_of_sylow
-- name    : WeilConjectures.GaloisCohomology.isZero_of_sylow
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:32.111315+00:00
-- url     : https://prove2.me/theorems/36ba6f71-f94c-5dad-825c-8ecc38e7bd4c
-- title:
--   Group cohomology of a finite group vanishes if it vanishes on all Sylow subgroups
-- statement:
--   Let $G$ be a finite group, $A$ a representation of $G$ over $k$ and $n\in\mathbb N$. If $H^n(P,A)=0$ for every prime $p$ and every Sylow $p$-subgroup $P$, then $H^n(G,A)=0$.
-- source:
--   Standard (restriction–corestriction). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

universe u
open CategoryTheory Limits
variable {k G : Type u} [CommRing k] [Group G]

theorem WeilConjectures.GaloisCohomology.isZero_of_sylow [Finite G] (A : Rep.{u} k G) (n : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      IsZero (groupCohomology (Rep.res P.1.subtype A) n)) :
    IsZero (groupCohomology A n) := by sorry
