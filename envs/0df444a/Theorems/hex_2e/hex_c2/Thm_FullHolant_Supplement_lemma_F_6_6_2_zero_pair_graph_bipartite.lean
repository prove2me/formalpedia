-- Prove2me | Theorems.hex_2e.hex_c2.Thm_FullHolant_Supplement_lemma_F_6_6_2_zero_pair_graph_bipartite
-- name    : FullHolant.Supplement.lemma_F_6_6_2_zero_pair_graph_bipartite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:03:14.869784+00:00
-- url     : https://prove2.me/theorems/2ec2e86b-86dd-54a6-9924-74dbbde158b7
-- title:
--   §F.6.6.2 — the zero-pair graph $Z^{\mathrm{cyc}}_f$ has complete bipartite components
-- statement:
--   Let $F:\{0,1\}^n\to\mathbb C$ be a nonzero tensor, and let $x^{0}$ be a supported string, $F(x^0)\ne0$. Let $Z$ be the graph on the variables $\{0,\dots,n-1\}$ in which $i$ and $j$ are adjacent when the support equation
--   $$F(x)\ne0\ \Longrightarrow\ x_i\ne x_j$$
--   holds. For any two variables $i,j$ in the same connected component of $Z$:
--
--   1. the parity $x_i\oplus x_j$ is the same for every supported string: if $F(x)\ne0$, then $x_i=x_j\iff x^0_i=x^0_j$;
--   2. $i$ and $j$ are adjacent in $Z$ if and only if $x^0_i\ne x^0_j$.
--
--   Thus every connected component of $Z$ is complete bipartite, and its two color classes are read off from any single supported string. In §F.6.6.2, $F=\tilde f$ is the Walsh tensor of $f$. By Equation (F.26) and two distinct phases, the edges of $Z$ are exactly the pairs of $Z^{\mathrm{cyc}}_f$, those on which every phase contraction vanishes. The bipartite structure is the starting point of Lemma F.6.25, which bounds the color classes and shows $Z^{\mathrm{cyc}}_f=\emptyset$ above arity four.
--
--   **Formalization Note.** Connectivity is the reflexive–transitive closure `Relation.ReflTransGen` of the adjacency relation. The identification of the adjacency relation with vanishing phase contractions is the separate published `lemma_F_6_25_zero_pairs`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, §F.6.6.2 ('Two phases in Equation (F.26) show that an edge is exactly the support equation f̃(x) ≠ 0 ⟹ x_i + x_j = 1. It follows that every connected component of Z^cyc_f is complete bipartite. An odd path forces unequal endpoint bits and hence supplies the corresponding edge. An even path forces equal bits and cannot also be a zero edge.'), p.F-48 (PDF p.66).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_6_2_zero_pair_graph_bipartite {n : ℕ} (f : (Fin n → Bool) → ℂ) (x₀ : Fin n → Bool) (hx₀ : f x₀ ≠ 0) :
    ∀ i j : Fin n,
      Relation.ReflTransGen (fun a b : Fin n => ∀ x, f x ≠ 0 → x a ≠ x b) i j →
      (∀ x, f x ≠ 0 → (x i = x j ↔ x₀ i = x₀ j)) ∧
      ((∀ x, f x ≠ 0 → x i ≠ x j) ↔ x₀ i ≠ x₀ j) := by sorry

end FullHolant.Supplement
