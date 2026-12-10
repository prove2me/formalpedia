-- Prove2me | Theorems.hex_1f.hex_d4.Thm_Airr_9SNABH_GaussianSteeringMultimode_matMul_id_right
-- name    : Airr_9SNABH.GaussianSteeringMultimode.matMul_id_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:17:05.602535+00:00
-- url     : https://prove2.me/theorems/1fd4e932-949b-59b8-ab72-257dcb12a234
-- title:
--   Mat Mul id right (ARR-2026-4A8FSJ64DF9SNABH)
-- statement:
--   Formalized theorem `Airr_9SNABH.GaussianSteeringMultimode.matMul_id_right` from **Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates** (`ARR-2026-4A8FSJ64DF9SNABH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/GaussianSteeringMultimode.lean` (`ARR-2026-4A8FSJ64DF9SNABH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates", AIRR.SCIENCE record ARR-2026-4A8FSJ64DF9SNABH, https://airr.science/papers/ARR-2026-4A8FSJ64DF9SNABH/ (DOI: 10.5281/zenodo.24652439) — lean/GaussianSteeringMultimode.lean#L387-L396

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem Airr_9SNABH.GaussianSteeringMultimode.matMul_id_right {m n : Nat} (A : MatQ m n) : matMul A (matId n) ≈ₘ A := by sorry
