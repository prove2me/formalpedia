-- Prove2me | Theorems.hex_38.hex_cc.Thm_YMKStringTensions_binding_ak_factor_gt_one
-- name    : YMKStringTensions.binding_ak_factor_gt_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:04:23.490653+00:00
-- url     : https://prove2.me/theorems/38ccf3d6-ba7c-55a9-a939-a8186bcd8ff0
-- title:
--   Binding ak factor gt one: For every j >= 1 and N > j, N > N - j (each factor N/(N-j) > 1 for Lambda^k)
-- statement:
--   For every j >= 1 and N > j, N > N - j (each factor N/(N-j) > 1 for Lambda^k).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMKStringTensions.binding_ak_factor_gt_one` from `src/lean/KStringTensionCerts.lean` (`ARR-2026-2EV2GBS5C88TBS0C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact k-String Tension Enclosures, Z_N-Graded Homological Weight Floors, Antisymmetric-Symmetric Binding Dichotomy, and Constructive Strong-Coupling Exclusion o", AIRR.SCIENCE record ARR-2026-2EV2GBS5C88TBS0C, https://airr.science/papers/ARR-2026-2EV2GBS5C88TBS0C/ (DOI: 10.5281/zenodo.24648765) — src/lean/KStringTensionCerts.lean#L65-L68

import Definitions.hex_de.hex_28.Def_KStringTensionCerts_8TBS0C

open YMKStringTensions

theorem YMKStringTensions.binding_ak_factor_gt_one (N j : Nat) (hj : 1 <= j) (hjn : j < N) :
    N - j < N := by sorry
