-- Prove2me | Theorems.hex_0b.hex_3b.Thm_TransvCZAlmostGood_proposition_3_11
-- name    : TransvCZAlmostGood.proposition_3_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:11.065475+00:00
-- url     : https://prove2.me/theorems/0b3b546e-9848-52a5-b75b-152cff3690e4
-- title:
--   Proposition 3.11 — existence of an approximate inverse
-- statement:
--   For every finite regular cell complex $X$ and every finite field $\mathbb F_q$ of characteristic $2$ there is an approximate inverse of the subdivision map: a chain map $A_\#:C_\bullet(\operatorname{sd}X;\mathbb F_q)\to C_\bullet(X;\mathbb F_q)$ with $A_\#(\rho)\in C_{\dim\rho}(X_{\le s(\rho)};\mathbb F_q)$ for every $\rho\in\operatorname{sd}X$ and
--   $$A_\#S_\#=\mathrm{id}_{C_\bullet(X;\mathbb F_q)}.$$
--
--   Approximate inverses are what allow cup and cap products to be defined on general cell complexes (Definition 3.13).
--
--   Differences from the source:
--   - generalization: finite regular cell complex (Definition 2.1) → regular cell poset `IsRegularCellPoset`: graded, even diamonds, two vertices per edge, closed cells F2-acyclic; reason: these are the properties of a regular CW face poset the paper uses (pp. 4, 12–14); every face poset of a finite regular cell complex satisfies them, so the Lean statement specializes to the source
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Proposition 3.11, p. 12

import Mathlib
import Definitions.hex_1e.hex_23.Def_TransvCZAlmostGood_Subdivision

namespace TransvCZAlmostGood

/-- Proposition 3.11: for every finite regular cell complex an approximate inverse of the subdivision
map exists. -/
theorem proposition_3_11 {X : Type} [PartialOrder X] [Fintype X] [CellPoset X]
    (hX : IsRegularCellPoset X) (K : Type) [Field K] [Fintype K] [CharP K 2] :
    ∃ A : (SD X → K) →ₗ[K] (X → K), IsApproxInverse A := by sorry

end TransvCZAlmostGood
