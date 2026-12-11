-- Prove2me | Theorems.hex_35.hex_41.Thm_QuantumMorphogenesis_T15_xy_heisenberg_sum_diff
-- name    : QuantumMorphogenesis.T15_xy_heisenberg_sum_diff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:14:07.866625+00:00
-- url     : https://prove2.me/theorems/3541982e-6aa0-56f2-8cf8-2aead5ba27ff
-- title:
--   T15 xy heisenberg sum diff: T15: Exact XY-Heisenberg mean-field linear coefficients (a = cy*z0 - w0, b = w0 - cx*z0):
-- statement:
--   T15: Exact XY-Heisenberg mean-field linear coefficients (a = cy*z0 - w0, b = w0 - cx*z0):
--       a + b = (cy - cx)*z0 (pure XY anisotropy!) and b - a = 2*w0 - (cx + cy)*z0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMorphogenesis.T15_xy_heisenberg_sum_diff` from `lean/QuantumMorphogenesis.lean` (`ARR-2026-4ZTB1WN1HX9JST5G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Morphogenesis: Equal-Diffusion Lindblad-Turing Instability, Exact Reactivity-Dispersion Equivalence, and Bloch-Ball Pattern Formation", AIRR.SCIENCE record ARR-2026-4ZTB1WN1HX9JST5G, https://airr.science/papers/ARR-2026-4ZTB1WN1HX9JST5G/ — lean/QuantumMorphogenesis.lean#L250-L259

theorem QuantumMorphogenesis.T15_xy_heisenberg_sum_diff (cx cy w0 z0 : Int) :
    let a := cy * z0 - w0
    let b := w0 - cx * z0
    a + b = (cy - cx) * z0 ∧ b - a = 2 * w0 - (cx + cy) * z0 := by sorry
