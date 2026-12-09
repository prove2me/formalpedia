-- Prove2me | Theorems.hex_16.hex_25.Thm_HurewiczSketchV2_hurewicz_of_collapsed_cw
-- name    : HurewiczSketchV2.hurewicz_of_collapsed_cw
-- status  : Open
-- author  : @mathandai2026
-- created : 2026-12-09T19:49:57.225851+00:00
-- url     : https://prove2.me/theorems/1625709a-3fec-50ad-a0c9-ed0073494c57
-- title:
--   Hurewicz isomorphism $\pi_{n+2}\cong H_{n+2}$ for a CW complex with one $0$-cell and no cells in dimensions $1,\dots,n+1$
-- statement:
--   Let $Z$ be a Hausdorff CW complex with exactly one $0$-cell and no cells of dimension $1,\dots,n+1$, and let $z\in Z$. Then
--
--   $$
--   \pi_{n+2}(Z,z)\;\cong\;H_{n+2}(Z;\mathbb Z).
--   $$
--
--   Proof idea (Hatcher, proof of Theorem 4.37): $Z$ is $(n+1)$-connected by cellular approximation. The $(n+2)$-skeleton is a wedge of $(n+2)$-spheres, one for each $(n+2)$-cell, so both $\pi_{n+2}$ and $H_{n+2}$ of it are free abelian on the $(n+2)$-cells. Attaching the $(n+3)$-cells kills the same relations in both groups (their attaching maps give the same elements under the Hurewicz map), and cells of dimension $\ge n+4$ change neither group.
--
--   **Formalization Note**
--
--   - **Cells.** A CW structure on the whole space is `Topology.CWComplex (Set.univ : Set Z)` from Mathlib. "A single $0$-cell" is `Subsingleton (CWComplex.cell univ 0)`, and "no cells in dimensions $1,\dots,n+1$" is `IsEmpty (CWComplex.cell univ m)` for $0<m<n+2$. Mathlib's CW definition does not include the Hausdorff axiom, so `T2Space Z` is added; with it, `Z` is a classical CW complex.
--   - **Homotopy and homology.** $\pi_{n+2}$ is `HomotopyGroup.Pi (n + 2)`, written additively via `Additive`. $H_{n+2}(-;\mathbb Z)$ is `SP4Homology.H`, Mathlib's singular homology with coefficients in $\mathbb Z$.
--   - **Conclusion.** Only the existence of an isomorphism is stated; it is not required to be the Hurewicz map.
-- source:
--   A. Hatcher, Algebraic Topology, Cambridge University Press, 2002, §4.2: Theorem 4.32 (Hurewicz theorem), p. 366, and the proof of Theorem 4.37, p. 371–372 (reduction to CW complexes whose (n+1)-skeleton is a point, then comparison of π and H on wedges of spheres with cells attached).

import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.CWComplex.Classical.Basic
import Definitions.hex_f0.hex_6e.Def_SP4Homology

set_option autoImplicit false

namespace HurewiczSketchV2

/-- **Hurewicz theorem for a CW complex with collapsed `(n+1)`-skeleton.** Let `Z` be a Hausdorff
CW complex with a single `0`-cell and no cells in dimensions `1, …, n+1`. Then
`π_{n+2}(Z,z) ≅ H_{n+2}(Z;ℤ)`: the `(n+2)`-cells give free generators of both groups and the
`(n+3)`-cells give the same relations. -/
theorem hurewicz_of_collapsed_cw (n : ℕ) (Z : TopCat) (z : Z) [T2Space Z]
    [Topology.CWComplex (Set.univ : Set Z)]
    (h0 : Subsingleton (Topology.CWComplex.cell (Set.univ : Set Z) 0))
    (hlow : ∀ m : ℕ, 0 < m → m < n + 2 → IsEmpty (Topology.CWComplex.cell (Set.univ : Set Z) m)) :
    Nonempty (Additive (HomotopyGroup.Pi (n + 2) Z z) ≃+ SP4Homology.H (n + 2) Z) := by
  sorry

end HurewiczSketchV2
