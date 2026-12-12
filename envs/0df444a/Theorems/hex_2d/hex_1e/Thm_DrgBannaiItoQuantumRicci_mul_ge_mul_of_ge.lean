-- Prove2me | Theorems.hex_2d.hex_1e.Thm_DrgBannaiItoQuantumRicci_mul_ge_mul_of_ge
-- name    : DrgBannaiItoQuantumRicci.mul_ge_mul_of_ge
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:50:12.788962+00:00
-- url     : https://prove2.me/theorems/2d1e9bc5-95ef-5fde-8db5-911df4c5f4b6
-- title:
--   Mul ge mul of ge (ARR-2026-75DC6J4B258428GV)
-- statement:
--   Formalized theorem `DrgBannaiItoQuantumRicci.mul_ge_mul_of_ge` from **The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Feit-Higman Sign Dichotomy, and Cospectral Separation of Doob and Twisted Grassmann Graphs** (`ARR-2026-75DC6J4B258428GV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L25-L30

theorem DrgBannaiItoQuantumRicci.mul_ge_mul_of_ge {a b c d : Int}
    (hab : a ≥ b) (hcd : c ≥ d) (hb : b ≥ 0) (hd : d ≥ 0) : a * c ≥ b * d := by sorry
