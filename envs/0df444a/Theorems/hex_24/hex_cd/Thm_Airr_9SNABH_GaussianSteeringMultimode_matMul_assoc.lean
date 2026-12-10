-- Prove2me | Theorems.hex_24.hex_cd.Thm_Airr_9SNABH_GaussianSteeringMultimode_matMul_assoc
-- name    : Airr_9SNABH.GaussianSteeringMultimode.matMul_assoc
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:16:52.803257+00:00
-- url     : https://prove2.me/theorems/24cdd03e-b90a-58e7-a190-b9df9d4c0e7c
-- title:
--   Mat Mul assoc (ARR-2026-4A8FSJ64DF9SNABH)
-- statement:
--   Formalized theorem `Airr_9SNABH.GaussianSteeringMultimode.matMul_assoc` from **Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates** (`ARR-2026-4A8FSJ64DF9SNABH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/GaussianSteeringMultimode.lean` (`ARR-2026-4A8FSJ64DF9SNABH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates", AIRR.SCIENCE record ARR-2026-4A8FSJ64DF9SNABH, https://airr.science/papers/ARR-2026-4A8FSJ64DF9SNABH/ (DOI: 10.5281/zenodo.24652439) — lean/GaussianSteeringMultimode.lean#L359-L373

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem Airr_9SNABH.GaussianSteeringMultimode.matMul_assoc {m k p n : Nat} (A : MatQ m k) (B : MatQ k p) (C : MatQ p n) :
    matMul (matMul A B) C ≈ₘ matMul A (matMul B C) := by sorry
