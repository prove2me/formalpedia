-- Prove2me | Theorems.hex_14.hex_bd.Thm_HurewiczSketchV2_low_homology_vanish_of_low_homotopy
-- name    : HurewiczSketchV2.low_homology_vanish_of_low_homotopy
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-19T13:50:45.083878+00:00
-- url     : https://prove2.me/theorems/14bd56a4-2e65-5343-b7d8-4b1f705013ca
-- title:
--   Low-dimensional Hurewicz vanishing: trivial low homotopy implies vanishing low homology
-- statement:
--   **Low-dimensional Hurewicz vanishing.** Let $Y$ be a space whose homotopy groups satisfy $\pi_k(Y,y)=0$ for all $k<r$ and every base point $y$. Then the integral singular homology of $Y$ vanishes in every degree $0<i<r$:
--   $$\forall i,\quad 0<i<r \implies H_i(Y;\mathbb{Z})=0.$$
--   This is the low-dimensional form of the Hurewicz theorem: the first nonzero homotopy group and the first nonzero homology group occur in the same degree, and there the Hurewicz map is an isomorphism. Degree zero is excluded because $H_0(Y)$ is the free abelian group on the path components of $Y$.
--
--   **Formalization Note** Mathlib 4.33 has the totally-disconnected vanishing lemma and the description of $H_0$ of a path-connected space, but no Hurewicz theorem relating low homotopy to low homology for an arbitrary space. This general statement is therefore recorded as an open leaf; the value used in the Hurewicz sketch is $r=n+2$ for a reduced CW model.
-- source:
--   A. Hatcher, Algebraic Topology, Cambridge University Press (2002), Theorem 4.32 (Hurewicz theorem) and §4.1 Proposition 4.12 (cellular homology of CW pairs).

import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Category.TopCat.Basic
import Definitions.hex_f0.hex_6e.Def_SP4Homology

set_option autoImplicit false

namespace HurewiczSketchV2

/-- Low-dimensional Hurewicz vanishing (the geometric heart of step 2).

If a space `Y` has trivial homotopy groups `π_k(Y,y)` for all `k < r` and every
base point `y`, then its integral singular homology vanishes in degrees
`0 < i < r`.  This is the low-dimensional form of the Hurewicz theorem: the
first nonzero homotopy group and the first nonzero homology group occur in the
same degree, and the Hurewicz map is an isomorphism there.

Degree zero is excluded: `H_0(Y)` is a free module on the path components of
`Y` and is nonzero whenever `Y` is nonempty.

Mathlib 4.33 has no Hurewicz theorem for an arbitrary space (only the totally
disconnected case and `H_0` of a path-connected space), so this is recorded as
an open leaf. -/
theorem low_homology_vanish_of_low_homotopy (r : ℕ) (Y : Type) [TopologicalSpace Y]
    (hconn : ∀ k : ℕ, k < r → ∀ y : Y, Subsingleton (HomotopyGroup.Pi k Y y)) :
    ∀ i : ℕ, 0 < i → i < r → CategoryTheory.Limits.IsZero (SP4Homology.H i Y) := by
  sorry
