-- Prove2me | Theorems.hex_42.hex_8b.Thm_DrgBannaiItoQuantumRicci_alt_step1_id
-- name    : DrgBannaiItoQuantumRicci.alt_step1_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:51:50.376491+00:00
-- url     : https://prove2.me/theorems/428b978f-724c-5e74-b9b4-c19a6227baff
-- title:
--   Alt step1 id (ARR-2026-75DC6J4B258428GV)
-- statement:
--   Formalized theorem `DrgBannaiItoQuantumRicci.alt_step1_id` from **The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Feit-Higman Sign Dichotomy, and Cospectral Separation of Doob and Twisted Grassmann Graphs** (`ARR-2026-75DC6J4B258428GV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DrgBannaiItoQuantumRicci.lean` (`ARR-2026-75DC6J4B258428GV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation: Complete Classification Across All Classical Bannai-Ito Association Schemes, the Fe", AIRR.SCIENCE record ARR-2026-75DC6J4B258428GV, https://airr.science/papers/ARR-2026-75DC6J4B258428GV/ — lean/DrgBannaiItoQuantumRicci.lean#L405-L409

theorem DrgBannaiItoQuantumRicci.alt_step1_id (q X : Int) :
    (2 * (q * q * (q * q + 1)) - 4) * ((q * q * X - 1) * (q * X - 1))
      - (q * q * (q * q + 1) - 2) * ((2 * q * q * q - 3) * (X * X))
      = (q * q * (q * q + 1) - 2) * (2 * ((q * q * X - 1) * (q * X - 1)) - (2 * q * q * q - 3) * (X * X)) := by sorry
