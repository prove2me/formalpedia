-- Prove2me | Theorems.hex_30.hex_e2.Thm_RecGaussColoring_Main_DN_distinct_nbrs
-- name    : RecGaussColoring.Main.DN.distinct_nbrs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:02:49.236011+00:00
-- url     : https://prove2.me/theorems/30e23c0d-a5cb-5157-9b6e-86f039433d87
-- title:
--   Few common neighbours force many distinct neighbours
-- statement:
--   Let $G$ be a graph in which every two distinct vertices have at most $\Psi$ common neighbours. Let $Z\neq\emptyset$ and $U$ be vertex sets and let $d=\frac1{|Z|}\sum_{z\in Z}d_U(z)$ be the average number of neighbours in $U$ of the vertices of $Z$. Then
--   $$|N_U(Z)|\ \ge\ \min\Big\{\frac d\Psi,\ |Z|\Big\}\cdot\frac d2 .$$
--
--   This is the expansion lemma behind the size bounds (11) for sparse cuts and side cuts in KTY24.
--
--   **Formalization Note** For $\Psi=0$ the quotient $d/\Psi$ is read as $0$.
-- source:
--   Kawarabayashi–Thorup, Combinatorial coloring of 3-colorable graphs, FOCS 2012, arXiv:1205.1254, Lemma 3 (p. 3); Kawarabayashi–Thorup–Yoneda, Better coloring of 3-colorable graphs, arXiv:2406.00357 (2024), Lemma 6; implicit in A. Blum, New approximation algorithms for graph coloring, J. ACM 41(3) (1994), author version cs.cmu.edu/~avrim/Papers/coloring_worstcase.pdf

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN

open RecGaussColoring.Main

theorem distinct_nbrs (I : Graph3) (Ψ : ℕ)
    (hcn : ∀ u v : Fin I.n, u ≠ v → (nb I u ∩ nb I v).card ≤ Ψ)
    (Z U : Finset (Fin I.n)) (hZ : Z.Nonempty) :
    min ((∑ z ∈ Z, (deg I U z : ℝ)) / Z.card / Ψ) (Z.card : ℝ) *
        ((∑ z ∈ Z, (deg I U z : ℝ)) / Z.card) / 2 ≤ ((nbSetIn I U Z).card : ℝ) := by sorry

end RecGaussColoring.Main.DN
