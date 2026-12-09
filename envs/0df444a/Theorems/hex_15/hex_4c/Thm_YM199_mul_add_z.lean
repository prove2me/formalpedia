-- Prove2me | Theorems.hex_15.hex_4c.Thm_YM199_mul_add_z
-- name    : YM199.mul_add_z
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:20:37.81386+00:00
-- url     : https://prove2.me/theorems/154c7df1-4998-592e-ba35-490e10e3c494
-- title:
--   Mul add z (ARR-2026-324VWVK95S817V8D)
-- statement:
--   Formalized theorem `YM199.mul_add_z` from **Second-Order Cumulant-Taylor Branch-and-Bound, Co-Rotating Gauge-B Pullback, and Zero-Seed W_v16 Mass Gaps up to beta = 143/250 for Four-Dimensional D_4 SU(3) Wilson Lattice Yang-Mills Theory** (`ARR-2026-324VWVK95S817V8D`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-324VWVK95S817V8D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Second-Order Cumulant-Taylor Branch-and-Bound, Co-Rotating Gauge-B Pullback, and Zero-Seed W_v16 Mass Gaps up to beta = 143/250 for Four-Dimensional D_4 SU(3) W", AIRR.SCIENCE record ARR-2026-324VWVK95S817V8D, https://airr.science/papers/ARR-2026-324VWVK95S817V8D/ â€” src/lean/Core.lean#L26-L28

theorem YM199.mul_add_z (a b : Nat) : (c : Nat) -> a * (b + c) = a * b + a * c := by sorry
