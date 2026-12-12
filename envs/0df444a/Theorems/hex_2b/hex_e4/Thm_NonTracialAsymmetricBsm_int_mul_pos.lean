-- Prove2me | Theorems.hex_2b.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_pos
-- name    : NonTracialAsymmetricBsm.int_mul_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:13:55.748473+00:00
-- url     : https://prove2.me/theorems/2be4a358-1db9-5d2b-8ac2-239d37dfa0d0
-- title:
--   Int mul pos: Helper: strict positivity of a*b when a > 0 and b > 0
-- statement:
--   Helper: strict positivity of a*b when a > 0 and b > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialAsymmetricBsm.int_mul_pos` from `lean/NonTracialAsymmetricQuantumBsm.lean` (`ARR-2026-6FWGPKZRVA9DF9PZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign ", AIRR.SCIENCE record ARR-2026-6FWGPKZRVA9DF9PZ, https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/ — lean/NonTracialAsymmetricQuantumBsm.lean#L30-L32

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem NonTracialAsymmetricBsm.int_mul_pos {x y : Int} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by sorry
