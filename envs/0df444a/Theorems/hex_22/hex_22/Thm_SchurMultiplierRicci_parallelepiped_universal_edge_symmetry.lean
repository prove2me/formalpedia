-- Prove2me | Theorems.hex_22.hex_22.Thm_SchurMultiplierRicci_parallelepiped_universal_edge_symmetry
-- name    : SchurMultiplierRicci.parallelepiped_universal_edge_symmetry
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:02:55.696636+00:00
-- url     : https://prove2.me/theorems/2222aadc-8ab0-53b8-a826-9edf98c70e9b
-- title:
--   Parallelepiped universal edge symmetry: Theorem 12 (Universal Edge-Symmetry Sign Identity for All Affine Parallelepipeds `M(Q_r)`):
-- statement:
--   Theorem 12 (Universal Edge-Symmetry Sign Identity for All Affine Parallelepipeds `M(Q_r)`):
--       For every pair of vertex coordinates `si, sj in {0, 1}`, the left-vertex and right-vertex
--       reciprocal signs agree identically:
--       `-(1 - 2 si)(si - sj) = +(1 - 2 sj)(si - sj) = (si - sj)^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurMultiplierRicci.parallelepiped_universal_edge_symmetry` from `lean/SchurMultiplierRicci.lean` (`ARR-2026-509WYBT8PJ953AWW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hadamard-Square Entropic Ricci Curvature of Schur Multiplier Quantum Markov Semigroups: Zero Entanglement Gap, Veronese-Bezout 2^r Rigidity, and Universal", AIRR.SCIENCE record ARR-2026-509WYBT8PJ953AWW, https://airr.science/papers/ARR-2026-509WYBT8PJ953AWW/ — lean/SchurMultiplierRicci.lean#L148-L156

theorem SchurMultiplierRicci.parallelepiped_universal_edge_symmetry (si sj : Int)
    (hi : si = 0 ∨ si = 1) (hj : sj = 0 ∨ sj = 1) :
    -(1 - 2 * si) * (si - sj) = (1 - 2 * sj) * (si - sj) ∧
    (1 - 2 * sj) * (si - sj) = (si - sj) * (si - sj) := by sorry
