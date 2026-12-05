-- Prove2me | Theorems.hex_46.hex_4e.Thm_WeilConjectures_Etale_exists_point_closed_affineLine
-- name    : WeilConjectures.Etale.exists_point_closed_affineLine
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:34:36.751826+00:00
-- url     : https://prove2.me/theorems/464ecd31-5d2f-5917-bfec-1a77d7c6e87f
-- title:
--   A point over a closed point, closed in the affine line over a local ring
-- statement:
--   Let $\varphi:B\to O$ with $O$ local, $f_0:W_0\to\operatorname{Spec}B$, and $X=W_0\times_{\operatorname{Spec}B}\operatorname{Spec}O$ with projections $\mathrm{fst}:X\to W_0$ and $\pi:X\to\operatorname{Spec}O$ locally of finite type. Let $c:X\to\mathbb A^1_O$ be locally of finite type over $\operatorname{Spec}O$ (with $\mathbb A^1_O\to\operatorname{Spec}O$ composing to $\pi$). If $w_0\in W_0$ is a closed point mapping to the image of the closed point of $\operatorname{Spec}O$, there is $z\in X$ with $\mathrm{fst}(z)=w_0$, $\pi(z)$ the closed point of $\operatorname{Spec}O$, and $c(z)$ a closed point of $\mathbb A^1_O$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Theorem 34.1 (tag 00FV), Hilbert Nullstellensatz, p. 68. Stacks Project, chapter Schemes (chapter PDF compiled 2026-07-14), Lemma 17.5 (tag 01JT), points of fibre products, p. 32. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open WeilConjectures.PoincareDuality.AcycLocal (piA1)

theorem WeilConjectures.Etale.exists_point_closed_affineLine {B O : Type} [CommRing B] [CommRing O]
    [IsLocalRing O] (φ : B →+* O) {W₀ X : Scheme.{0}} (f₀ : W₀ ⟶ Spec (.of B)) (fst : X ⟶ W₀)
    (π : X ⟶ Spec (.of O)) (H : IsPullback fst π f₀ (Spec.map (CommRingCat.ofHom φ)))
    [LocallyOfFiniteType π] (c : X ⟶ Spec (.of O[X])) [LocallyOfFiniteType c]
    (hc : c ≫ piA1 O = π) (w₀ : W₀) (hw₀ : IsClosed ({w₀} : Set W₀))
    (hm : f₀ w₀ = Spec.map (CommRingCat.ofHom φ) (IsLocalRing.closedPoint O)) :
    ∃ z : X, fst z = w₀ ∧ π z = IsLocalRing.closedPoint O ∧ IsClosed ({c z} : Set (Spec (.of O[X]))) := by sorry
