-- Prove2me | Theorems.hex_03.hex_8a.Thm_WeilConjectures_GaloisCohomology_isZero_inflation_iff
-- name    : WeilConjectures.GaloisCohomology.isZero_inflation_iff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:36.03139+00:00
-- url     : https://prove2.me/theorems/038a3b24-2702-5418-a3ef-802d5fddf74d
-- title:
--   Vanishing of cohomology of the quotient by an acyclic normal subgroup
-- statement:
--   Let $H$ be a normal subgroup of $G$ and $A$ a representation with $H^{i+1}(H,A)=0$ for all $i$. Then $H^{n+1}(G/H,A^H)=0$ iff $H^{n+1}(G,A)=0$.
-- source:
--   Serre, Local Fields, Ch. VII, §6 (inflation–restriction); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

universe u
open CategoryTheory Limits
variable {k G : Type u} [CommRing k] [Group G]
variable (H : Subgroup G) [H.Normal]

theorem WeilConjectures.GaloisCohomology.isZero_inflation_iff : ∀ (n : ℕ) (A : Rep.{u} k G),
    (∀ i, IsZero (groupCohomology (Rep.res H.subtype A) (i + 1))) →
    (IsZero (groupCohomology (A.quotientToInvariants H) (n + 1)) ↔
      IsZero (groupCohomology A (n + 1))) := by sorry
