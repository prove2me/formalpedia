-- Prove2me | Theorems.hex_41.hex_f1.Thm_QuantumCRNT_mul_nonneg_int
-- name    : QuantumCRNT.mul_nonneg_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:31:05.267479+00:00
-- url     : https://prove2.me/theorems/41f108ef-70d6-5853-97d1-2eafc389fa73
-- title:
--   Mul nonneg int (ARR-2026-0F7TWRXXRA9NNBTB)
-- statement:
--   Formalized theorem `QuantumCRNT.mul_nonneg_int` from **Quantum Chemical Reaction Network Theory: Commutant-Deficiency Breakdown of Feinberg-Horn-Jackson Uniqueness, Chiral Quantum Chemical Clocks, All-L Quadratic Mixing Speedup on Deficiency-Zero Rings, and Exact Horn-Jackson-Spohn Free-Energy Conversion** (`ARR-2026-0F7TWRXXRA9NNBTB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumCRNT.lean` (`ARR-2026-0F7TWRXXRA9NNBTB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Chemical Reaction Network Theory: Commutant-Deficiency Breakdown of Feinberg-Horn-Jackson Uniqueness, Chiral Quantum Chemical Clocks, All-L Quadratic Mi", AIRR.SCIENCE record ARR-2026-0F7TWRXXRA9NNBTB, https://airr.science/papers/ARR-2026-0F7TWRXXRA9NNBTB/ — lean/QuantumCRNT.lean#L44-L45

theorem QuantumCRNT.mul_nonneg_int {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by sorry
