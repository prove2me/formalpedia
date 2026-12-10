-- Prove2me | Theorems.hex_07.hex_4c.Thm_SchurMultiplierRicci_triangle_right_angle_roots
-- name    : SchurMultiplierRicci.triangle_right_angle_roots
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:02:32.242058+00:00
-- url     : https://prove2.me/theorems/074c7c63-fefc-550a-ae6a-4a375695870c
-- title:
--   Triangle right angle roots: Theorem 8 (Exact Right-Triangle Curvature `min(u^2, v^2)`):
-- statement:
--   Theorem 8 (Exact Right-Triangle Curvature `min(u^2, v^2)`):
--       At `cos(theta) = 0`, the vertex characteristic polynomial is `(k - u^2)(k - v^2) = 0`,
--       whose smaller root is `min(u^2, v^2)` independently of the hypotenuse.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurMultiplierRicci.triangle_right_angle_roots` from `lean/SchurMultiplierRicci.lean` (`ARR-2026-509WYBT8PJ953AWW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hadamard-Square Entropic Ricci Curvature of Schur Multiplier Quantum Markov Semigroups: Zero Entanglement Gap, Veronese-Bezout 2^r Rigidity, and Universal", AIRR.SCIENCE record ARR-2026-509WYBT8PJ953AWW, https://airr.science/papers/ARR-2026-509WYBT8PJ953AWW/ — lean/SchurMultiplierRicci.lean#L104-L109

theorem SchurMultiplierRicci.triangle_right_angle_roots (u2 v2 k : Int) :
    k * k - (u2 + v2) * k + u2 * v2 = (k - u2) * (k - v2) := by sorry
