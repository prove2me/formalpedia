-- Prove2me | Theorems.hex_27.hex_4a.Thm_NonPerronKyFan_mohar_improvement_all_k_core
-- name    : NonPerronKyFan.mohar_improvement_all_k_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:34:17.311802+00:00
-- url     : https://prove2.me/theorems/274a2c27-104e-539e-9db7-075e29014eab
-- title:
--   Mohar improvement all k core: Cleared-denominator all-k core of the strict Mohar improvement (1 + C_R(k))/2 < (1 + sqrt(k))/2:
-- statement:
--   Cleared-denominator all-k core of the strict Mohar improvement (1 + C_R(k))/2 < (1 + sqrt(k))/2:
--       for every integer k >= 2, (k + 1)^2 * k - (k - 1)^2 * (k + 2) = 2*k^2 + 4*k - 2 > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonPerronKyFan.mohar_improvement_all_k_core` from `src/lean/NonPerronKyFanCore.lean` (`ARR-2026-0JMFAFR2MM84NSH4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity, Sharp Improvements on Mohar's Bound, and Disk-Hermitian Quantum Separation", AIRR.SCIENCE record ARR-2026-0JMFAFR2MM84NSH4, https://airr.science/papers/ARR-2026-0JMFAFR2MM84NSH4/ (DOI: 10.5281/zenodo.24731467) — src/lean/NonPerronKyFanCore.lean#L209-L236

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem NonPerronKyFan.mohar_improvement_all_k_core (k : Int) (hk : 2 ≤ k) :
    (k + 1) * (k + 1) * k - (k - 1) * (k - 1) * (k + 2)
      = 2 * k * k + 4 * k - 2 ∧
    0 < 2 * k * k + 4 * k - 2 := by sorry
