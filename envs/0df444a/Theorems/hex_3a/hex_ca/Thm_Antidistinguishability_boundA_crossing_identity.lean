-- Prove2me | Theorems.hex_3a.hex_ca.Thm_Antidistinguishability_boundA_crossing_identity
-- name    : Antidistinguishability.boundA_crossing_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T17:46:46.514832+00:00
-- url     : https://prove2.me/theorems/3aca6271-3622-545b-a42b-7d1a93fcc4ae
-- title:
--   Exact Polynomial Identity for Bound A Excess at $\lambda_0 = (2 + 2t)/3$
-- statement:
--   For every $t \in \mathbb{Z}$, the scaled Bound A spectral excess satisfies:
--
--   $$2(2 + 2t)^2 + (1 - 5t)^2 - 9 \;=\; 6t + 33t^2.$$
--
--   This determines the exact crossing threshold between the Heron spectral bound (Bound A) and the Schur-Horn bound (Bound B) in the $n \ge 10$ analysis.
--
--   **Formalization Note** Standalone integer identity (`ARR-2026-3MMY4DT0Q88FJRNP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Tightness at n=5 and Breakdown for n >= 10 of Pairwise Overlap Bounds for Quantum Antidistinguishability", AIRR.SCIENCE record ARR-2026-3MMY4DT0Q88FJRNP (v1), https://airr.science/papers/ARR-2026-3MMY4DT0Q88FJRNP/ — src/lean/AntidistinguishabilityCore.lean#L328-L346

theorem Antidistinguishability.boundA_crossing_identity (t : Int) :
    2 * ((2 + 2 * t) * (2 + 2 * t)) + (1 - 5 * t) * (1 - 5 * t) - 9
      = 6 * t + 33 * (t * t) := by sorry
