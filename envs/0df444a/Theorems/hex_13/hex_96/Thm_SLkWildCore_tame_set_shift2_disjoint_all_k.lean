-- Prove2me | Theorems.hex_13.hex_96.Thm_SLkWildCore_tame_set_shift2_disjoint_all_k
-- name    : SLkWildCore.tame_set_shift2_disjoint_all_k
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:17:45.964655+00:00
-- url     : https://prove2.me/theorems/13964d5d-0285-5fc6-973e-ca24b2d832a0
-- title:
--   Tame set shift2 disjoint all k: Universal +2 disjoint-shift theorem for ALL ranks k >= 3 (Theorem 4):
-- statement:
--   Universal +2 disjoint-shift theorem for ALL ranks k >= 3 (Theorem 4):
--       T_k = {k-1, 2k-1, 2k} mod (2k+1) and T_k + 2 = {k+1, 0, 1} mod (2k+1) are disjoint.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SLkWildCore.tame_set_shift2_disjoint_all_k` from `src/lean/SLkWildCore.lean` (`ARR-2026-2CENJW9FJX869AMT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Wild Density of SL_2- and SL_k-Tilings over Commutative Rings: Complete Classification for Finite Rings, Middle-Row Rank-Drop Obstructions, and the Rank-3 Phase", AIRR.SCIENCE record ARR-2026-2CENJW9FJX869AMT, https://airr.science/papers/ARR-2026-2CENJW9FJX869AMT/ (DOI: 10.5281/zenodo.24641738) — src/lean/SLkWildCore.lean#L475-L491

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem SLkWildCore.tame_set_shift2_disjoint_all_k (k r : Nat) (hk : k ≥ 3) :
    let P := 2 * k + 1
    let d := r % P
    let inT (x : Nat) : Prop := x = k - 1 ∨ x = 2 * k - 1 ∨ x = 2 * k
    ¬ (inT d ∧ inT ((d + P - 2) % P)) := by sorry
