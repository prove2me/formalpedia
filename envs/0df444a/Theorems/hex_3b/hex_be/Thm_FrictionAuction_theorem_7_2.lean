-- Prove2me | Theorems.hex_3b.hex_be.Thm_FrictionAuction_theorem_7_2
-- name    : FrictionAuction.theorem_7_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:31.542958+00:00
-- url     : https://prove2.me/theorems/3bbe145d-fcc8-5acd-bac4-46da824de61c
-- title:
--   Theorem 7.2 — optimal potentials of the lexicographic convex-flow dual are π⁰ + επ¹
-- statement:
--   Let $D=(V,A)$ be a directed graph, $P\subseteq\mathbb R^V$ a polyhedron, $c^0,c^1\in\mathbb R^A$, and $\varepsilon$ an infinitesimal. Let $\pi^0$ be an optimal potential of (21) with $\varepsilon=0$ and $\pi^1$ an optimal potential of (22), i.e. of $\max\{\min_{y\in P^0}\langle\pi,y\rangle:\delta\pi=c^1\}$ with $P^0=\arg\min_{y\in P}\langle\pi^0,y\rangle$. Then $\pi^0+\varepsilon\pi^1$ is an optimal potential of (21), $\max\{\min_{y\in P}\langle\pi,y\rangle:\delta\pi=c^0+\varepsilon c^1\}$. Conversely, any optimal potential of (21) is written in this form.
--
--   Differences from the source:
--   - encoding: ε > 0 sufficiently small in (21) → ε a lexicographic infinitesimal: potentials of (21) are V → ℝ ×ₗ ℝ and π⁰ + επ¹ is toLex (π⁰_v, π¹_v); reason: Section 7.2 is applied with ε = γ of Section 4, which p. 15 makes lexicographic; the proof treats ⟨π⁰ + επ¹, y⟩ as lexicographic minimization (p. 26)
--   - encoding: optimal potential of max_π min_{y∈P} ⟨π, y⟩ s.t. δπ = c → π feasible, its inner minimum attained at some y ∈ P, and its value ≥ every lower bound of ⟨π', ·⟩ on P for every feasible π'; reason: the value of a potential is a minimum when it is optimal; comparing with lower bounds treats an unbounded competitor as −∞ and avoids real or lexicographic infima, which ℝ ×ₗ ℝ need not have
--   - encoding: directed graph D = (V, A), polyhedron P ⊆ R^V → finite types V, A with src tgt : A → V; P the solution set of finitely many linear inequalities; reason: Lean convention; parallel arcs allowed, as in the source's generality
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Theorem 7.2, p. 26

import Mathlib
import Definitions.hex_26.hex_a8.Def_FrictionAuction_ConvexFlow

namespace FrictionAuction

/-- **Theorem 7.2** (Oki and Sato, arXiv:2604.10563v3, Theorem 7.2, p. 26). Let `π⁰` be an
optimal potential of (21) with `ε = 0` and `π¹` an optimal potential of (22). Then `π⁰ + επ¹` is
an optimal potential of (21). Conversely, any optimal potential of (21) is written in this form.

Here `D = (V, A)` is a directed graph, `P ⊆ ℝ^V` a polyhedron, `c⁰, c¹ ∈ ℝ^A`, (21) is
`max_π min_{y ∈ P} ⟨π, y⟩` s.t. `δπ = c⁰ + εc¹` with `ε` infinitesimal, and (22) is
`max_π min_{y ∈ P⁰} ⟨π, y⟩` s.t. `δπ = c¹`, `P⁰ = argmin_{y ∈ P} ⟨π⁰, y⟩`.

**Formalization Note.** `ε` is a lexicographic infinitesimal (Section 7.2 uses it as `γ` in
Section 4), so a potential of (21) is `V → ℝ ×ₗ ℝ` and `π⁰ + επ¹` is `toLex (π⁰_v, π¹_v)`. In the
converse, `π⁰` and `π¹` are optimal for (21) with `ε = 0` and for (22) built from that `π⁰`. -/
theorem theorem_7_2 {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
    (src tgt : A → V) (P : Set (V → ℝ)) (hP : IsPolyhedron P) (c0 c1 : A → ℝ) :
    (∀ π0 π1 : V → ℝ, IsOptPotential src tgt P c0 π0 →
        IsOptPotential src tgt (argminSet P π0) c1 π1 →
        IsOptPotentialLex src tgt P c0 c1 (fun v => toLex (π0 v, π1 v))) ∧
      ∀ π : V → ℝ ×ₗ ℝ, IsOptPotentialLex src tgt P c0 c1 π →
        ∃ π0 π1 : V → ℝ, IsOptPotential src tgt P c0 π0 ∧
          IsOptPotential src tgt (argminSet P π0) c1 π1 ∧
          π = fun v => toLex (π0 v, π1 v) := by sorry

end FrictionAuction
