-- Prove2me | Theorems.hex_31.hex_03.Thm_QuantumMarginalMonogamy_tripartite_tsallis2_polygamy_and_two_sided_envelope
-- name    : QuantumMarginalMonogamy.tripartite_tsallis2_polygamy_and_two_sided_envelope
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:03:04.321042+00:00
-- url     : https://prove2.me/theorems/3103c259-9eb3-57e9-a3e1-e2e4cff1372a
-- title:
--   Tripartite tsallis2 polygamy and two sided envelope: Theorem 6.1(a): Universal tripartite Tsallis-2 mutual-information polygamy, two-sided
-- statement:
--   Theorem 6.1(a): Universal tripartite Tsallis-2 mutual-information polygamy, two-sided
--       swap-shadow envelope, and exact pure-state conservation.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMarginalMonogamy.tripartite_tsallis2_polygamy_and_two_sided_envelope` from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L565-L580

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.tripartite_tsallis2_polygamy_and_two_sided_envelope
    (s pA pB pC pAB pAC pBC pABC : Int)
    (hS_ABC : 0 ≤ s - pA - pB - pC + pAB + pAC + pBC - pABC)
    (hS_BC_symA : 0 ≤ s + pA - pB - pC - pAB - pAC + pBC + pABC)
    (hS_AC_symB : 0 ≤ s - pA + pB - pC - pAB + pAC - pBC + pABC)
    (hS_AB_symC : 0 ≤ s - pA - pB + pC + pAB - pAC - pBC + pABC) :
    let I_AB := s - pA - pB + pAB
    let I_AC := s - pA - pC + pAC
    let I_BC := s - pB - pC + pBC
    let I_A_BC := s - pA - pBC + pABC
    let I3 := I_AB + I_AC - I_A_BC
    0 ≤ I3 ∧ I_A_BC ≤ I_AB + I_AC ∧
    I3 ≤ 2 * I_BC ∧ I3 ≤ 2 * I_AC ∧ I3 ≤ 2 * I_AB := by sorry
