-- Prove2me | Theorems.hex_30.hex_2e.Thm_DegenerateFlexibleColoring_T20_exact_discrete_gains_d21_to_d25
-- name    : DegenerateFlexibleColoring.T20_exact_discrete_gains_d21_to_d25
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:46:07.885719+00:00
-- url     : https://prove2.me/theorems/302e2039-f4e8-5a65-98a1-c5329b5adee2
-- title:
--   T20 exact discrete gains d21 to d25: T20: Exact Certification of Additional Large-d Gains at d = 21, 22, 24, 25 (Theorem 1):
-- statement:
--   T20: Exact Certification of Additional Large-d Gains at d = 21, 22, 24, 25 (Theorem 1):
--       Beating floor((d + 2) * (2 - 1/e)) across d in {21, 22, 24, 25}!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DegenerateFlexibleColoring.T20_exact_discrete_gains_d21_to_d25` from `src/lean/DegenerateFlexibleColoringCert.lean` (`ARR-2026-2D22NKE9TE90NT7R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharpened Discrete Min-Cut Recurrences, Conflict-Chromatic Omega(1/d^2) Flexibility, and Universal Mutual-Exclusion Gadgets for d-Degenerate List Coloring", AIRR.SCIENCE record ARR-2026-2D22NKE9TE90NT7R, https://airr.science/papers/ARR-2026-2D22NKE9TE90NT7R/ (DOI: 10.5281/zenodo.24641984) — src/lean/DegenerateFlexibleColoringCert.lean#L336-L343

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem DegenerateFlexibleColoring.T20_exact_discrete_gains_d21_to_d25 :
    sharpMinCutAllS 21 36 9 = true ∧
    sharpMinCutAllS 22 38 7 = true ∧
    sharpMinCutAllS 24 41 9 = true ∧
    sharpMinCutAllS 25 43 8 = true := by sorry
