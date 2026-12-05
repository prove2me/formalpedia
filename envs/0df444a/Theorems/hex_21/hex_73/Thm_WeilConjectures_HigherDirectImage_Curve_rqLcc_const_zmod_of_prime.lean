-- Prove2me | Theorems.hex_21.hex_73.Thm_WeilConjectures_HigherDirectImage_Curve_rqLcc_const_zmod_of_prime
-- name    : WeilConjectures.HigherDirectImage.Curve.rqLcc_const_zmod_of_prime
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:27.230147+00:00
-- url     : https://prove2.me/theorems/2173fe19-3ebc-5c3e-a154-085b7e570a1f
-- title:
--   Dévissage to prime coefficients
-- statement:
--   Let $f:\bar X\to V$ and $n\neq0$. If $R^qf_*(\mathbb Z/\ell)$ is finite locally constant for all $q$ and all primes $\ell\mid n$, then so is $R^qf_*(\mathbb Z/n)$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.6 (tag 03RX), p. 101. Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 16.6 (tag 05TE), p. 58. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_91.hex_12.Def_WeilConjectures_P1Proper_JShriek

open WeilConjectures
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open scoped ZeroObject
open WeilConjectures.Etale WeilConjectures.P1Proper.JShriek WeilConjectures.Etale.TorsionColim
set_option backward.isDefEq.respectTransparency.types false
variable {Xb V : Scheme.{0}} (f : Xb ⟶ V)

theorem WeilConjectures.HigherDirectImage.Curve.rqLcc_const_zmod_of_prime (n : ℕ) [NeZero n]
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → RqLcc f (const Xb (zmodAb.{0} ℓ))) :
    RqLcc f (const Xb (zmodAb.{0} n)) := by sorry
