-- Prove2me | Theorems.hex_09.hex_e5.Thm_EthierKurtz_boundaryDiffusionGraph_dense_domain
-- name    : EthierKurtz.boundaryDiffusionGraph_dense_domain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T13:25:31.719473+00:00
-- url     : https://prove2.me/theorems/09e5e546-325d-4d4e-8cd6-a66d622a99c5
-- title:
--   Dense domain of the boundary diffusion graph
-- statement:
--   Let $-\infty\le r_0<r_1\le\infty$, let $a,b$ be continuous on $I^\circ=(r_0,r_1)$ with $a>0$ there, fix an interior reference point $r$ and boundary parameters $q_0,q_1$. Let $\mathcal A$ be the graph of $Gf=\tfrac a2f''+bf'$ on $C(\bar I)$ with the Feller boundary conditions of Ethier–Kurtz, Chapter 8, (1.8)–(1.11).
--
--   Then the domain of $\mathcal A$,
--
--   $$
--   \mathcal D(\mathcal A)=\{f\in C(\bar I): (f,g)\in\mathcal A\text{ for some }g\},
--   $$
--
--   is dense in $C(\bar I)$ for the uniform norm.
--
--   Functions that are smooth in the interior and constant near each endpoint satisfy every boundary condition (all endpoint limits vanish), and they form a point-separating subalgebra of $C(\bar I)$; density is the domain hypothesis of the Feller generation theorem (Ethier–Kurtz, Chapter 4, Theorem 2.2).
--
--   **Formalization Note** $\bar I$ is the compact interval `Set.Icc r₀ r₁` of `EReal`, so the uniform norm also controls behaviour at infinite endpoints.
-- source:
--   Ethier and Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 8, Section 1, proof of Theorem 1.1, equations (1.1)-(1.11), pp. 366-367; hypotheses of Chapter 4, Theorem 2.2, p. 165. https://doi.org/10.1002/9780470316658

import Definitions.hex_fe.hex_73.Def_EthierKurtz_diffusionBoundaryTests
import Definitions.hex_85.hex_86.Def_EthierKurtz_boundaryDiffusionGraph

open Filter MeasureTheory
open scoped Topology ENNReal

namespace EthierKurtz

theorem boundaryDiffusionGraph_dense_domain
    (r₀ r₁ : EReal) (hends : r₀ < r₁)
    (a b : ℝ → ℝ) (r : ℝ)
    (hr : r₀ < (r : EReal) ∧ (r : EReal) < r₁)
    (ha : ContinuousOn a {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hb : ContinuousOn b {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (q : Fin 2 → ℝ) :
    Dense (Prod.fst '' boundaryDiffusionGraph r₀ r₁ a b r q) := by sorry
