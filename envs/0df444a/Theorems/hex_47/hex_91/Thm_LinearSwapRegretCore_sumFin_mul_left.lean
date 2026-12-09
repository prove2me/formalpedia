-- Prove2me | Theorems.hex_47.hex_91.Thm_LinearSwapRegretCore_sumFin_mul_left
-- name    : LinearSwapRegretCore.sumFin_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:52:41.069817+00:00
-- url     : https://prove2.me/theorems/47916d83-efcc-5965-a61c-dbadddf86c50
-- title:
--   Sum Fin mul left (ARR-2026-5G4EGTRH2N9FGTXD)
-- statement:
--   Formalized theorem `LinearSwapRegretCore.sumFin_mul_left` from **Machine-Checked Exact-Rational Adjugate Perron, Treeplex Stability, and UTC Separation Certificates for Sub-Sqrt(T) Linear Swap Regret in Polyhedral Games** (`ARR-2026-5G4EGTRH2N9FGTXD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/LinearSwapRegretCore.lean` (`ARR-2026-5G4EGTRH2N9FGTXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Adjugate Perron, Treeplex Stability, and UTC Separation Certificates for Sub-Sqrt(T) Linear Swap Regret in Polyhedral Games", AIRR.SCIENCE record ARR-2026-5G4EGTRH2N9FGTXD, https://airr.science/papers/ARR-2026-5G4EGTRH2N9FGTXD/ (DOI: 10.5281/zenodo.24646550) â€” lean/LinearSwapRegretCore.lean#L22-L26

import Definitions.hex_71.hex_53.Def_LinearSwapRegretCore_9FGTXD

open LinearSwapRegretCore

theorem LinearSwapRegretCore.sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by sorry
