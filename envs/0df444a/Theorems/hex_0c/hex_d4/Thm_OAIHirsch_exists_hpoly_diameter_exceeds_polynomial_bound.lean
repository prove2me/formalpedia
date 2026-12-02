-- Prove2me | Theorems.hex_0c.hex_d4.Thm_OAIHirsch_exists_hpoly_diameter_exceeds_polynomial_bound
-- name    : OAIHirsch.exists_hpoly_diameter_exceeds_polynomial_bound
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T21:13:59.071373+00:00
-- url     : https://prove2.me/theorems/0cd4e448-c4c4-579d-82ea-131fbf842fb7
-- title:
--   For all c and k there is a nonempty bounded H-polytope with combinatorial diameter above c(n+d)^k
-- statement:
--   For all natural numbers $c$ and $k$ there are $d, n \in \mathbb{N}$, vectors $a_1, \dots, a_n \in \mathbb{R}^d$ and reals $b_1, \dots, b_n$ such that the polytope $P = \{x \in \mathbb{R}^d \mid \langle a_i, x\rangle \le b_i \text{ for all } i\}$ is nonempty and bounded, and `Hirsch.DiamLE P (c * (n + d) ^ k)` fails: some two vertices of $P$ are not joined by a walk of at most $c\,(n+d)^k$ steps, each step staying put or crossing an edge. Here `Hirsch.Hpoly`, `Hirsch.DiamLE` are the definitions of the mission *The Polynomial Hirsch Conjecture*, so this is the negation of its goal `Hirsch.polynomial_hirsch_conjecture`, written as a family: no choice of $c$ and $k$ gives a bound.
--
--   The polytopes come from OpenAI's disproof of the polynomial Hirsch conjecture ("Superpolynomial graph diameter of simple polytopes", November 24, 2026), through the Proved statement `OAI.Geometry.Hirsch.capped`, which supplies polytopes whose inequality system is regular (the normals of the inequalities active at any point are independent). For such a polytope the inequalities that touch it correspond to its facets, and the dimension of the ambient space equals the dimension of the polytope, so $n$ is the number of facets and $d$ the dimension, both small compared with the edge distance between two of its vertices.
-- source:
--   OpenAI, "Superpolynomial graph diameter of simple polytopes" (2026-11-24), OpenAI Math Release, https://github.com/openai/math (result family 380), Theorem 1.1 with s(n) = 1; via the statement OAI.Geometry.Hirsch.capped on prove2.me; encoding of the mission "The Polynomial Hirsch Conjecture"

import Definitions.hex_58.hex_c5.Def_Hirsch_model

namespace OAIHirsch

theorem exists_hpoly_diameter_exceeds_polynomial_bound :
    ∀ c k : ℕ, ∃ (d n : ℕ) (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ),
      (Hirsch.Hpoly a b).Nonempty ∧ Bornology.IsBounded (Hirsch.Hpoly a b) ∧
      ¬ Hirsch.DiamLE (Hirsch.Hpoly a b) (c * (n + d) ^ k) := by
  sorry

end OAIHirsch
