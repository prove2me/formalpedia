-- Prove2me | Theorems.hex_44.hex_d1.Thm_FiniteEnergyPlane_exists_continuousOn_partner_of_forall_exists
-- name    : FiniteEnergyPlane.exists_continuousOn_partner_of_forall_exists
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-13T21:22:47.33815+00:00
-- url     : https://prove2.me/theorems/44d115ea-9c30-56e2-8a8f-92a2572b614a
-- title:
--   A continuous partner map on a disc from pointwise partners with the same image
-- statement:
--   Let $X$ be a Hausdorff space, let $W,V\subset\mathbb{C}$ be open with $W\neq\emptyset$, and let $f:\mathbb{C}\to X$ be continuous on $W$ and on $V$ and locally injective on $V$ (every $\zeta\in V$ has a disc on which $f$ is injective). Let $E\subset\mathbb{C}$ be countable and suppose that every $z\in W\setminus E$ has a partner: a point $z'\in V$, $z'\neq z$, with $f(z')=f(z)$. Then there are a disc $B_r(z_1)\subset W$ and a map $g$, continuous on $B_r(z_1)$ with values in $V$, such that
--   $$f(g(z))=f(z)\quad(z\in B_r(z_1)),\qquad g(z_1)\neq z_1 .$$
--
--   Role: a selection principle that turns "every point has a partner with the same image" into a continuous partner map on a disc, used to study self-overlaps of maps of surfaces.
--
--   **Formalization Note** Local injectivity is `∀ ζ ∈ V, ∃ δ > 0, Set.InjOn f (ball ζ δ)`; the partner hypothesis is `∀ z ∈ W \ E, ∃ z' ∈ V, z' ≠ z ∧ f z' = f z` with `E.Countable`; the conclusion gives `z₁`, `r > 0`, `g` with `ball z₁ r ⊆ W`, `ContinuousOn g (ball z₁ r)`, `Set.MapsTo g (ball z₁ r) V`, `g z₁ ≠ z₁` and `f (g z) = f z` on the disc.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Theorem 1.14 and Section 10

import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology

/-- Baire selection of a continuous partner map. Let `f : ℂ → X` be continuous on open sets `W`
and `V`, locally injective on `V`, and suppose every point of `W` outside a countable set `E`
has a different point of `V` with the same image under `f`. Then on some ball in `W` there is a
continuous map `g` into `V` with `f ∘ g = f` and `g z₁ ≠ z₁` at the centre. -/
theorem exists_continuousOn_partner_of_forall_exists {X : Type*} [TopologicalSpace X]
    [T2Space X] (f : ℂ → X) (W V : Set ℂ) (hW : IsOpen W) (hWne : W.Nonempty) (hV : IsOpen V)
    (hfW : ContinuousOn f W) (hfV : ContinuousOn f V)
    (hloc : ∀ ζ ∈ V, ∃ δ > (0 : ℝ), Set.InjOn f (ball ζ δ))
    (E : Set ℂ) (hE : E.Countable) (hpart : ∀ z ∈ W \ E, ∃ z' ∈ V, z' ≠ z ∧ f z' = f z) :
    ∃ z₁ : ℂ, ∃ r > (0 : ℝ), ∃ g : ℂ → ℂ, ball z₁ r ⊆ W ∧ ContinuousOn g (ball z₁ r) ∧
      Set.MapsTo g (ball z₁ r) V ∧ g z₁ ≠ z₁ ∧ ∀ z ∈ ball z₁ r, f (g z) = f z := by
  sorry

end FiniteEnergyPlane
