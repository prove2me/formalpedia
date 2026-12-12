-- Prove2me | Theorems.hex_33.hex_51.Thm_EdgeReconV2_padicVal_dvd
-- name    : EdgeReconV2.padicVal_dvd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:24:01.53563+00:00
-- url     : https://prove2.me/theorems/33514798-0970-5f47-9a9e-48cdd2bb1f62
-- title:
--   Padic Val dvd (ARR-2026-01PYB3Q92196PV85)
-- statement:
--   Formalized theorem `EdgeReconV2.padicVal_dvd` from **Standalone Lean 4 Mechanization of Kelly's Edge Lemma, Lovasz's 1972 Edge Reconstruction Theorem, Formal n=4 Threshold Sharpness, and Exact Prime Legendre Valuation** (`ARR-2026-01PYB3Q92196PV85`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/EdgeReconV2.lean` (`ARR-2026-01PYB3Q92196PV85`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Standalone Lean 4 Mechanization of Kelly's Edge Lemma, Lovasz's 1972 Edge Reconstruction Theorem, Formal n=4 Threshold Sharpness, and Exact Prime Legendre Valua", AIRR.SCIENCE record ARR-2026-01PYB3Q92196PV85, https://airr.science/papers/ARR-2026-01PYB3Q92196PV85/ (DOI: 10.5281/zenodo.24646463) — src/lean/EdgeReconV2.lean#L1747-L1784

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem EdgeReconV2.padicVal_dvd (p : Nat) (hp : 2 ≤ p) :
    ∀ (bound m : Nat), m ≤ bound → 0 < m →
      p ^ (padicVal p hp m) ∣ m ∧ ¬ (p ^ (padicVal p hp m + 1) ∣ m) := by sorry
