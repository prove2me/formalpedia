-- Prove2me | Theorems.hex_47.hex_57.Thm_Antidistinguishability_boundB_crossing_identity
-- name    : Antidistinguishability.boundB_crossing_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T17:46:57.957489+00:00
-- url     : https://prove2.me/theorems/475719c8-c134-50e1-895b-e52416f6b7b4
-- title:
--   Exact Polynomial Identity for Bound B Excess at $\lambda_0 = (2 + 2t)/3$
-- statement:
--   For every $t \in \mathbb{Z}$, the scaled Bound B spectral excess satisfies:
--
--   $$9(1 - t)^2 + 24t(1 - 5t) - 9 \;=\; 6t - 111t^2.$$
--
--   Combined with `concave_quadratic_endpoint_min`, this certifies the positive lower floor across Regime 2a.
--
--   **Formalization Note** Standalone integer identity (`ARR-2026-3MMY4DT0Q88FJRNP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Tightness at n=5 and Breakdown for n >= 10 of Pairwise Overlap Bounds for Quantum Antidistinguishability", AIRR.SCIENCE record ARR-2026-3MMY4DT0Q88FJRNP (v1), https://airr.science/papers/ARR-2026-3MMY4DT0Q88FJRNP/ — src/lean/AntidistinguishabilityCore.lean#L348-L358

theorem Antidistinguishability.boundB_crossing_identity (t : Int) :
    9 * ((1 - t) * (1 - t)) + 24 * t * (1 - 5 * t) - 9
      = 6 * t - 111 * (t * t) := by sorry
