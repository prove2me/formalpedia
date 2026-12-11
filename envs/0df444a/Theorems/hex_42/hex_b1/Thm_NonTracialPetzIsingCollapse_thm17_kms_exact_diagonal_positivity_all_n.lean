-- Prove2me | Theorems.hex_42.hex_b1.Thm_NonTracialPetzIsingCollapse_thm17_kms_exact_diagonal_positivity_all_n
-- name    : NonTracialPetzIsingCollapse.thm17_kms_exact_diagonal_positivity_all_n
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:53:26.565732+00:00
-- url     : https://prove2.me/theorems/42b15b54-d421-5584-8589-1c3397c0d9a4
-- title:
--   Thm17 kms exact diagonal positivity all n: Theorem 17: Exact Universal Positivity of the KMS Asymptotic Curvature Spectrum for ALL n >= 1:
-- statement:
--   Theorem 17: Exact Universal Positivity of the KMS Asymptotic Curvature Spectrum for ALL n >= 1:
--       For multiplicative KMS (f''(1) = -1/4, 1 + 4*f''(1) = 0), every Pauli string of weight w >= 1
--       with |nX - nY| <= w has exact eigenvalue w + (nX - nY)/(4*w) >= 3/4 (cleared: 4*w^2 + (nX - nY) >= 3*w).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialPetzIsingCollapse.thm17_kms_exact_diagonal_positivity_all_n` from `lean/NonTracialPetzIsingCollapse.lean` (`ARR-2026-2NC07PWERW9S0RHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial Petz Metric Splitting, Unique Harmonic-Metric Survival, Simultaneous-Healing No-Go, and Exact SU(2) Spin-Coherent Entanglement Collapse on n-Qubit D", AIRR.SCIENCE record ARR-2026-2NC07PWERW9S0RHX, https://airr.science/papers/ARR-2026-2NC07PWERW9S0RHX/ — lean/NonTracialPetzIsingCollapse.lean#L195-L205

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem NonTracialPetzIsingCollapse.thm17_kms_exact_diagonal_positivity_all_n (w dxy : Int) (hw : w ≥ 1) (hd : -w ≤ dxy) :
    4 * w * w + dxy ≥ 3 * w := by sorry
