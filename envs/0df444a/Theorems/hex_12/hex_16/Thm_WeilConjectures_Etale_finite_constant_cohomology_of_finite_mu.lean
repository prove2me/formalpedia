-- Prove2me | Theorems.hex_12.hex_16.Thm_WeilConjectures_Etale_finite_constant_cohomology_of_finite_mu
-- name    : WeilConjectures.Etale.finite_constant_cohomology_of_finite_mu
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:36.174241+00:00
-- url     : https://prove2.me/theorems/1216164c-d2e7-578d-9561-f5edab36a4c0
-- title:
--   Finiteness with finite constant coefficients from finiteness with $\mu_n$
-- statement:
--   Let $k$ be algebraically closed, $X$ a scheme over $k$, $G$ a finite abelian group whose order is invertible in $k$ and $q\in\mathbb N$. If $H^q(X_{\mathrm{et}},\mu_n)$ is finite for every $n\ge 1$ invertible in $k$, then $H^q(X_{\mathrm{et}},G)$ is finite.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, §5, the case of an affine smooth curve (Kummer sequence, finiteness of $H^q(X,\mu_n)$, vanishing for $q>1$), p. 56 (PDF p. 72). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.finite_constant_cohomology_of_finite_mu
    {k : Type} [hk : Field k] [hclosed : IsAlgClosed k]
    {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k))
    (G : Type) [hG : AddCommGroup G] [hFiniteG : Finite G]
    (hOrder : (Nat.card G : k) ≠ 0) (q : ℕ)
    (hCyclic : ∀ (n : ℕ) [NeZero n], (n : k) ≠ 0 → Finite ((mu X n).H q)) :
    Finite ((const X (AddCommGrpCat.of (ULift.{1} G))).H q) := by sorry
