-- Prove2me | Theorems.hex_3e.hex_b2.Thm_WeilConjectures_PoincareDuality_TrC2_bijective_of_levels
-- name    : WeilConjectures.PoincareDuality.TrC2.bijective_of_levels
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:08:36.80553+00:00
-- url     : https://prove2.me/theorems/3eb28846-e2be-59f8-968c-cd63f4c8d338
-- title:
--   A map between two copies of $\mathbb Q_\ell/\mathbb Z_\ell$ compatible with surjective finite levels is bijective
-- statement:
--   Let $\varphi:A''\to A$ be a homomorphism between two groups isomorphic to $\mathbb Q_\ell/\mathbb Z_\ell$. Suppose given, for each $\nu$, groups $B''_\nu,B_\nu$ of order $\ell^{\nu+1}$ killed by $\ell^{\nu+1}$, injections $B''_\nu\to A''$, $B_\nu\to A$ and surjections $\varphi_\nu:B''_\nu\to B_\nu$ compatible with $\varphi$. Then $\varphi$ is bijective.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Duality inputs transported along a finite étale cover”; no specific literature source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement

open WeilConjectures WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem WeilConjectures.PoincareDuality.TrC2.bijective_of_levels {A'' A : Type*} [AddCommGroup A''] [AddCommGroup A] (φ : A'' →+ A)
    (eA'' : A'' ≃+ QlZl ℓ) (eA : A ≃+ QlZl ℓ) (B'' B : ℕ → Type*) [∀ ν, AddCommGroup (B'' ν)]
    [∀ ν, AddCommGroup (B ν)] (ι'' : ∀ ν, B'' ν →+ A'') (ι : ∀ ν, B ν →+ A)
    (φν : ∀ ν, B'' ν →+ B ν) (hι'' : ∀ ν, Function.Injective (ι'' ν))
    (hι : ∀ ν, Function.Injective (ι ν)) (hc'' : ∀ ν, Nat.card (B'' ν) = ℓ ^ (ν + 1))
    (hc : ∀ ν, Nat.card (B ν) = ℓ ^ (ν + 1)) (hk'' : ∀ ν (b : B'' ν), ℓ ^ (ν + 1) • b = 0)
    (hk : ∀ ν (b : B ν), ℓ ^ (ν + 1) • b = 0) (hφν : ∀ ν, Function.Surjective (φν ν))
    (hnat : ∀ ν b, φ (ι'' ν b) = ι ν (φν ν b)) : Function.Bijective φ := by sorry
