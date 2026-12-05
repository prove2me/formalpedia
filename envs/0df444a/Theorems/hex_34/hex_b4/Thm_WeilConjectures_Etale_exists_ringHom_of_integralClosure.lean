-- Prove2me | Theorems.hex_34.hex_b4.Thm_WeilConjectures_Etale_exists_ringHom_of_integralClosure
-- name    : WeilConjectures.Etale.exists_ringHom_of_integralClosure
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:23.048242+00:00
-- url     : https://prove2.me/theorems/34b424e9-8d9b-5f54-aaad-5ab698e49834
-- title:
--   Maps out of the normalization extend to the generic algebra
-- statement:
--   Let $B_F=S^{-1}H$, $E$ finite étale over $B_F$, $H\to B_2$, and $\kappa$ a ring map from the integral closure of $B_2$ in $B_2\otimes_HE$ to $T$ inverting the image of $S$. There is $\chi:E\to T$ with $\chi(h)=\kappa(h)$ for $h\in H$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing AlgebraicGeometry
open scoped TensorProduct nonZeroDivisors

theorem WeilConjectures.Etale.exists_ringHom_of_integralClosure (H B₂ BF E : Type) [CommRing H] [CommRing B₂]
    [CommRing BF] [CommRing E] [Algebra H B₂] [Algebra H BF] [Algebra BF E] [Algebra H E]
    [IsScalarTower H BF E] [Module.Finite BF E] [Algebra.Etale BF E] (S : Submonoid H)
    [IsLocalization S BF] (T : Type) [CommRing T]
    (κ : integralClosure B₂ (B₂ ⊗[H] E) →+* T)
    (hκ : ∀ s ∈ S, IsUnit (κ (algebraMap B₂ _ (algebraMap H B₂ s)))) :
    ∃ χ : E →+* T, ∀ h : H, χ (algebraMap H E h) = κ (algebraMap B₂ _ (algebraMap H B₂ h)) := by sorry
