-- Prove2me | Theorems.hex_24.hex_0a.Thm_AlgebraicGeometry_mem_connectedComponentIn_fibre_pullback_iff
-- name    : AlgebraicGeometry.mem_connectedComponentIn_fibre_pullback_iff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:00.27704+00:00
-- url     : https://prove2.me/theorems/240a5300-09ca-56c9-bebb-2b9ee97e9989
-- title:
--   $X^0$ commutes with base change
-- statement:
--   For $f:X\to Y$ with a section $\sigma$ ($f\circ\sigma=\mathrm{id}$), $X^0$ denotes the set of points $x$ lying in the connected component of the fibre $f^{-1}(f(x))$ that contains $\sigma(f(x))$. Let $f:X\to Y$ be smooth with a section $\sigma$ and $g:Y'\to Y$, with $X'=X\times_YY'$ and the induced section. A point $x'\in X'$ lies in $X'^0$ if and only if its image in $X$ lies in $X^0$.
-- source:
--   Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Lemma 29.2 (tag 055M), p. 86. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.mem_connectedComponentIn_fibre_pullback_iff
    {X Y Y' : Scheme.{0}} (f : X ⟶ Y) [Smooth f] (σ : Y ⟶ X) (hσ : σ ≫ f = 𝟙 Y) (g : Y' ⟶ Y)
    (x' : ↥(pullback f g)) :
    x' ∈ connectedComponentIn (pullback.snd f g ⁻¹' {pullback.snd f g x'})
        (pullback.lift (g ≫ σ) (𝟙 Y')
          (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp]) (pullback.snd f g x')) ↔
      pullback.fst f g x' ∈
        connectedComponentIn (f ⁻¹' {f (pullback.fst f g x')}) (σ (f (pullback.fst f g x'))) := by sorry
