-- Prove2me | Theorems.hex_02.hex_ad.Thm_FiniteFields_Schemes_qPowerFrobenius_comp
-- name    : FiniteFields.Schemes.qPowerFrobenius_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T12:57:43.900792+00:00
-- url     : https://prove2.me/theorems/02adfdde-ee7d-59d5-900a-ec0b1d10bdba
-- title:
--   Composition of q-power Frobenius endomorphisms
-- statement:
--   Let $k$ be a finite field of characteristic $p$ and $q=|k|$. For every scheme $X$ over $\operatorname{Spec}k$ and all $m,n\in\mathbb N$, the $q^m$-power Frobenius endomorphism of $X$ over $k$ followed by the $q^n$-power Frobenius endomorphism is the $q^{m+n}$-power Frobenius endomorphism.
-- source:
--   Elementary; no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open FiniteFields.Schemes

universe u

variable {k : Type u} [Field k] [Finite k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

theorem FiniteFields.Schemes.qPowerFrobenius_comp (X : Over (Spec (.of k))) (m n : ℕ) :
    qPowerFrobenius_over p X m ≫ qPowerFrobenius_over p X n =
      qPowerFrobenius_over p X (m + n) := by sorry
