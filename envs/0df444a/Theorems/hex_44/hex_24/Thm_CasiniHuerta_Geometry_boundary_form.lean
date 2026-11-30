-- Prove2me | Theorems.hex_44.hex_24.Thm_CasiniHuerta_Geometry_boundary_form
-- name    : CasiniHuerta.Geometry.boundary_form
-- status  : Open
-- author  : @naimengye
-- created : 2026-11-25T18:31:45.471696+00:00
-- url     : https://prove2.me/theorems/4424105b-10d7-4944-aa12-3ca94c7129b9
-- title:
--   Eq. (27) — for sets in one hyperplane the flux (13) is a double integral over the boundaries
-- statement:
--   Let $D\ge2$, let $F, G$ be continuously differentiable on $(0,\infty)$ and satisfy the conservation equation (16), let $C = G - F$, and let $H$ be differentiable on $(0,\infty)$ with $C(l) = (D-1)l^{2D-3}H'(l)$ (24). Let $A, B$ be $C^1$ domains of the space-like hyperplane $t = 0\cong\mathbb R^{D-1}$ with closed (compact) boundaries $\partial A, \partial B$ and disjoint closures, at least one of them bounded; the other may be unbounded, like the cutoff complement $-A_\epsilon$ of (29) or the exterior of a sphere in (39) (for $D = 2$: finite unions of open intervals and half-lines). Then:
--
--   1. if both sets are bounded, or if $C$ satisfies the constraints of Section 3, $C\ge0$ and $C'\le0$ on $(0,\infty)$ (which control the integrals at infinity), the extensive mutual information (13), which for sets in this hyperplane is $I(A,B) = \int_A dx\int_B dy\,F(|x-y|)/|x-y|^{2(D-1)}$, equals
--   $$I(A,B) = \int_{\partial A}d\sigma_x\int_{\partial B}d\sigma_y\,H(|x-y|)\,\big(\vec\eta^{\,A}_x\cdot\vec\eta^{\,B}_y\big), \qquad (27)$$
--   where $\vec\eta^{\,A}, \vec\eta^{\,B}$ are the outward unit normals and $\sigma$ is the $(D-2)$-dimensional surface measure (counting measure on endpoints for $D=2$, with normals $\pm1$);
--   2. the right side of (27) is unchanged when $H$ is replaced by $H + k$ for any constant $k$.
--
--   Formula (27) is the paper's explicit extensive mutual information: it depends only on the boundaries, and Section 4 evaluates it for intervals, polygons and spheres.
--
--   Differences from the source:
--   - reading: A, B contained in the same spatial hyperplane, with closed surfaces ∂A, ∂B (regularity unstated) → C¹ domains with compact frontiers and disjoint closures, at least one of them bounded; when one is unbounded, C ≥ 0 and C' ≤ 0 on (0, ∞); reason: outward normals and surface integrals require a C¹ boundary, and the paper calls ∂A, ∂B closed; touching sets make both sides diverge; two unbounded sets with disjoint closures and compact boundaries exist only for D = 2 (two half-lines), where the volume integral diverges; for an unbounded set the integrals at infinity converge under the paper's Section 3 constraints, which say exactly that C is positive and decreasing (p. 5), while bounded sets need no constraint
--   - reading: F, G differentiated freely → F, G continuously differentiable on (0, ∞); reason: the integrations by parts behind (27) use continuous second derivatives of H; this excludes only F, G that are differentiable but not continuously differentiable
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 5 (PDF 5), Eq. (27) and the two following sentences

import Mathlib
import Definitions.hex_cc.hex_d1.Def_CasiniHuerta_Current_cFunction
import Definitions.hex_de.hex_29.Def_CasiniHuerta_Current_hFunction
import Definitions.hex_b5.hex_55.Def_CasiniHuerta_Geometry_Hyperplane

open CasiniHuerta.Current

namespace CasiniHuerta.Geometry

/-- arXiv:0812.1773v2, Eq. (27), p. 5 (PDF 5). Let `D ≥ 2`, `F, G` continuously differentiable on
`(0, ∞)` satisfying (16), `C = G - F`, and `H` differentiable on `(0, ∞)` with
`C(l) = (D-1) l^{2D-3} H'(l)` (24). Let `A, B` be `C¹` domains of the space-like hyperplane
`t = 0 ≅ ℝ^{D-1}` with closed (compact) boundaries `∂A, ∂B` and disjoint closures, at least one of
them bounded (the other may be unbounded, like the cutoff complement `-A_ε` of (29) or the exterior
of a sphere in (39)). Then
1. the extensive mutual information (13),
   `I(A, B) = ∫_A dx ∫_B dy F(|x - y|) / |x - y|^{2(D-1)}`, equals
   `∫_{∂A} dσ_x ∫_{∂B} dσ_y H(|x - y|) (η⃗^A_x · η⃗^B_y)` (27), with `η⃗^A, η⃗^B` the outward unit
   normals and `σ` the `(D-2)`-dimensional surface measure (counting measure on the endpoints when
   `D = 2`), whenever both sets are bounded, or `C` satisfies the constraints of Section 3
   (`C ≥ 0`, `C' ≤ 0` on `(0, ∞)`, p. 5), which control the integrals at infinity;
2. the right side does not change when `H` is replaced by `H + k` for a constant `k`.

Formalization Note: for an unbounded set the volume integral converges only under a decay
condition; the paper's own constraints `C ≥ 0`, `C' ≤ 0` (equivalently (18) and (21), see
Eqs. (22)–(23)) give it. For bounded sets no constraint on `C` is needed. -/
theorem boundary_form (D : ℕ) (hD : 2 ≤ D) (F G H : ℝ → ℝ)
    (hF : ContDiffOn ℝ 1 F (Set.Ioi 0)) (hG : ContDiffOn ℝ 1 G (Set.Ioi 0))
    (hode : ConservationODE D F G) (hH : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ H l)
    (hHC : IsHFor D (cFunction F G) H)
    (A B : Set (EuclideanSpace ℝ (Fin (D - 1)))) (hA : IsC1Domain A) (hB : IsC1Domain B)
    (hAc : IsCompact (frontier A)) (hBc : IsCompact (frontier B))
    (hbdd : Bornology.IsBounded A ∨ Bornology.IsBounded B)
    (hAB : Disjoint (closure A) (closure B)) :
    ((Bornology.IsBounded A ∧ Bornology.IsBounded B) ∨
        (∀ l : ℝ, 0 < l → 0 ≤ cFunction F G l ∧ deriv (cFunction F G) l ≤ 0) →
      hyperplaneMI D F A B = boundaryForm D H A B) ∧
    ∀ k : ℝ, boundaryForm D (fun l => H l + k) A B = boundaryForm D H A B := by sorry

end CasiniHuerta.Geometry
