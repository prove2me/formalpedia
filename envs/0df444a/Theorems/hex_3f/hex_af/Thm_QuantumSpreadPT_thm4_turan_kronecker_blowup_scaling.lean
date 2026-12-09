-- Prove2me | Theorems.hex_3f.hex_af.Thm_QuantumSpreadPT_thm4_turan_kronecker_blowup_scaling
-- name    : QuantumSpreadPT.thm4_turan_kronecker_blowup_scaling
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:02:20.65388+00:00
-- url     : https://prove2.me/theorems/3faf34cb-9760-5367-a33d-aa82a55663e4
-- title:
--   Thm4 turan kronecker blowup scaling: Theorem 4: Exact Turan-Frobenius Kronecker blowup scaling identity and small-k constants
-- statement:
--   Theorem 4: Exact Turan-Frobenius Kronecker blowup scaling identity and small-k constants.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumSpreadPT.thm4_turan_kronecker_blowup_scaling` from `src/lean/QuantumSpreadPhaseTransitionCore.lean` (`ARR-2026-4R1WQXW64A9RJV71`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Spectral Spread Phase Transition ((2/sqrt(3))n -> sqrt(2)n), Bipartite Persistence, and Quaternionic Exactness on Turan Blowups Across R, C, H", AIRR.SCIENCE record ARR-2026-4R1WQXW64A9RJV71, https://airr.science/papers/ARR-2026-4R1WQXW64A9RJV71/ â€” src/lean/QuantumSpreadPhaseTransitionCore.lean#L144-L149

import Definitions.hex_bd.hex_ac.Def_QuantumSpreadPhaseTransitionCore_9RJV71

open QuantumSpreadPT QuantumSpreadPT.ZG QuantumSpreadPT.ZQ

theorem QuantumSpreadPT.thm4_turan_kronecker_blowup_scaling (a k : Int) :
    (2 * (2 * a * a * (k * (k - 1))) = 4 * (a * a * (k * (k - 1)))) ∧
    (2 * (3 * (3 - 1)) = 12 ∧ 2 * (4 * (4 - 1)) = 24 ∧ 2 * (5 * (5 - 1)) = 40) := by sorry
