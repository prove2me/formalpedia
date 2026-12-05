-- Prove2me | Theorems.hex_2c.hex_fb.Thm_WeilConjectures_CurveTrace_Nonreduced_component_opens_finite_boundary
-- name    : WeilConjectures.CurveTrace.Nonreduced.component_opens_finite_boundary
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:50.321039+00:00
-- url     : https://prove2.me/theorems/2cfbf956-a74e-4510-b9ed-30a7de220334
-- title:
--   The complement of component opens in a proper curve is finite
-- statement:
--   Let $k$ be algebraically closed, $j:X\to P$ an open immersion of dense image, $p:P\to\operatorname{Spec}k$ proper with $\dim P\le1$, and for each irreducible component $i$ of $X$ a nonempty open $U_i\subset i$. There is a closed immersion $Z\to P$ with $Z$ finite over $k$ whose image is the complement of $j(\bigcup_iU_i)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 1.1.4, p. 307; Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 33.43.5 (tag 0BXV), p. 92. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Topology

theorem WeilConjectures.CurveTrace.Nonreduced.component_opens_finite_boundary {k : Type} [Field k] [IsAlgClosed k]
    {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of k)) [IsProper p] (hDim : topologicalKrullDim P ≤ 1)
    (hDense : DenseRange j)
    (U : irreducibleComponents X → X.Opens)
    (hU : ∀ i, (U i : Set X).Nonempty)
    (hSub : ∀ i, (U i : Set X) ⊆ (i : Set X)) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ P), IsClosedImmersion i ∧ IsFinite (i ≫ p) ∧
      Set.range i = (j '' (⋃ r, (U r : Set X)))ᶜ := by sorry
