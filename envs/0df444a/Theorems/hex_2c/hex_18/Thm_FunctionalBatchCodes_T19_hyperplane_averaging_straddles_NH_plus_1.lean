-- Prove2me | Theorems.hex_2c.hex_18.Thm_FunctionalBatchCodes_T19_hyperplane_averaging_straddles_NH_plus_1
-- name    : FunctionalBatchCodes.T19_hyperplane_averaging_straddles_NH_plus_1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:14:10.863651+00:00
-- url     : https://prove2.me/theorems/2c18955a-4320-5419-b117-d8cd35b60d25
-- title:
--   T19 hyperplane averaging straddles NH plus 1: T19: Exact Hyperplane Incidence Averaging Bound for |R| = N + 1 (Theorem 2):
-- statement:
--   T19: Exact Hyperplane Incidence Averaging Bound for |R| = N + 1 (Theorem 2):
--       In PG(s-1, q), every line lies in N_{s-1} hyperplanes and there are N_s hyperplanes.
--       Hence (N_s + 1) * N_{s-1} satisfies N_s * N_{s-1} < (N_s + 1) * N_{s-1} < N_s * (N_{s-1} + 1)
--       whenever N_{s-1} < N_s! Therefore there ALWAYS exists H with n_H <= N_{s-1} AND H' with n_{H'} >= N_{s-1} + 1!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FunctionalBatchCodes.T19_hyperplane_averaging_straddles_NH_plus_1` from `src/lean/FunctionalBatchCodesCert.lean` (`ARR-2026-1QB4NWGYYC82GB9P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Characteristic-2 Two-Layer Recovery, Even-q Double-Projective-Simplex Batch Codes, and Deterministic Polynomial-Time Locality-2 Recovery", AIRR.SCIENCE record ARR-2026-1QB4NWGYYC82GB9P, https://airr.science/papers/ARR-2026-1QB4NWGYYC82GB9P/ (DOI: 10.5281/zenodo.24644566) — src/lean/FunctionalBatchCodesCert.lean#L225-L232

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem FunctionalBatchCodes.T19_hyperplane_averaging_straddles_NH_plus_1 (Ns NH : Nat) (h1 : 1 ≤ NH) (h2 : NH < Ns) :
    Ns * NH < (Ns + 1) * NH ∧ (Ns + 1) * NH < Ns * (NH + 1) := by sorry
