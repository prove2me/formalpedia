-- Prove2me | Theorems.hex_0b.hex_b5.Thm_WeilConjectures_Etale_Henselization_eq_liftOut
-- name    : WeilConjectures.Etale.Henselization.eq_liftOut
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:24.391011+00:00
-- url     : https://prove2.me/theorems/0bb57bca-df1c-5c93-906d-5d5e84f136f0
-- title:
--   Uniqueness of maps from the henselization of a pair
-- statement:
--   Let $(C,J)$ be a henselian pair over $R$ with $IC\subseteq J$. Every ring map $\Lambda:R^h\to C$ compatible with $R$ equals the canonical map `liftOut`.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02): henselization of a pair as a filtered colimit of étale algebras, p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_68.hex_c1.Def_FiniteFields_Etale_HenselianEtaleEquivalence_IntegralClosureComponentHeavy
import Definitions.hex_71.hex_0c.Def_WeilConjectures_Etale_PairHenselizationLiftOutHeavy
import Mathlib

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.Henselization
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open WeilConjectures.Etale
variable {R : Type} [CommRing R] (I : Ideal R) {C : Type} [CommRing C] [Algebra R C]
  (J : Ideal C) [HenselianRing C J] (hIJ : I.map (algebraMap R C) ≤ J)

theorem WeilConjectures.Etale.Henselization.eq_liftOut (Λ : pairHenselization I →+* C)
    (hΛ : ∀ r : R, Λ (algebraMap R (pairHenselization I) r) = algebraMap R C r) :
    Λ = liftOut I J hIJ := by sorry
