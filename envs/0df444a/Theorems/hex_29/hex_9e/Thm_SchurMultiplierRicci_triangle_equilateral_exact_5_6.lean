-- Prove2me | Theorems.hex_29.hex_9e.Thm_SchurMultiplierRicci_triangle_equilateral_exact_5_6
-- name    : SchurMultiplierRicci.triangle_equilateral_exact_5_6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:02:19.830492+00:00
-- url     : https://prove2.me/theorems/299e6f71-a98a-59a6-a27a-7984ad6370de
-- title:
--   Triangle equilateral exact 5 6: Theorem 6 (Exact Equilateral Triangle Curvature `5/6`):
-- statement:
--   Theorem 6 (Exact Equilateral Triangle Curvature `5/6`):
--       At `c = 1/2` (`p = 1, q = 2`), the acute branch `(q^2 + p^2)/(q(q+p))` equals `5/6`
--       and is strictly smaller than the obtuse branch `(q + p)/q = 3/2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurMultiplierRicci.triangle_equilateral_exact_5_6` from `lean/SchurMultiplierRicci.lean` (`ARR-2026-509WYBT8PJ953AWW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hadamard-Square Entropic Ricci Curvature of Schur Multiplier Quantum Markov Semigroups: Zero Entanglement Gap, Veronese-Bezout 2^r Rigidity, and Universal", AIRR.SCIENCE record ARR-2026-509WYBT8PJ953AWW, https://airr.science/papers/ARR-2026-509WYBT8PJ953AWW/ — lean/SchurMultiplierRicci.lean#L88-L94

theorem SchurMultiplierRicci.triangle_equilateral_exact_5_6 :
    (2 * 2 + 1 * 1 : Int) * 6 = 5 * (2 * (2 + 1)) ∧
    5 * 2 < 3 * 6 := by sorry
