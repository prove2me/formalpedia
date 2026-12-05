-- Prove2me | Theorems.hex_01.hex_19.Thm_WeilConjectures_Etale_eq_span_root_of_isMaximal
-- name    : WeilConjectures.Etale.eq_span_root_of_isMaximal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:49.06887+00:00
-- url     : https://prove2.me/theorems/0119e3c2-58c0-5978-a595-8854bf754bfb
-- title:
--   The maximal ideal of $A[x]/(x^e-\pi)$ is $(x)$
-- statement:
--   Let $A$ be a discrete valuation ring with uniformizer $\pi$ and $e>0$. Every maximal ideal of $A[x]/(x^e-\pi)$ equals $(x)$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.2 (tag 09EV), p. 343. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open Polynomial IsLocalRing
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  (π : A) (hπ : Irreducible π) (e : ℕ) (he : 0 < e)
include hπ he

theorem WeilConjectures.Etale.eq_span_root_of_isMaximal (M : Ideal (AdjoinRoot (X ^ e - C π))) [M.IsMaximal] :
    M = Ideal.span {AdjoinRoot.root (X ^ e - C π)} := by sorry
