-- Prove2me | Theorems.hex_22.hex_fc.Thm_QuantumWassersteinQEC_code_513_krylov_syndrome_exact
-- name    : QuantumWassersteinQEC.code_513_krylov_syndrome_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:46:41.726398+00:00
-- url     : https://prove2.me/theorems/22fc46ad-fa2c-5f3c-b808-63cafd9e32a7
-- title:
--   Code 513 krylov syndrome exact: Exact stabilizer syndrome-weight average for `[[5,1,3]]` / `C₅ = AME(5,2)`:
-- statement:
--   Exact stabilizer syndrome-weight average for `[[5,1,3]]` / `C₅ = AME(5,2)`:
--       Krylov error-ball dimensions `[1, 16, 31, 32]` yield syndrome-weight counts
--       `(w=0: 1, w=1: 15, w=2: 15, w=3: 1)` and exact mean `(0·1 + 1·15 + 2·15 + 3·1)/32 = 48/32 = 3/2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumWassersteinQEC.code_513_krylov_syndrome_exact` from `src/lean/QuantumWassersteinQEC.lean` (`ARR-2026-3GCNVM2FFH8Q888V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws, Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and Entanglement-Assiste", AIRR.SCIENCE record ARR-2026-3GCNVM2FFH8Q888V, https://airr.science/papers/ARR-2026-3GCNVM2FFH8Q888V/ — src/lean/QuantumWassersteinQEC.lean#L228-L235

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem QuantumWassersteinQEC.code_513_krylov_syndrome_exact :
    let num1 := (32 - 1) + (32 - 16) + (32 - 31)
    let num2 := 0 * 1 + 1 * 15 + 2 * 15 + 3 * 1
    num1 = 48 ∧ num2 = 48 ∧ 2 * num1 = 3 * 32 := by sorry
