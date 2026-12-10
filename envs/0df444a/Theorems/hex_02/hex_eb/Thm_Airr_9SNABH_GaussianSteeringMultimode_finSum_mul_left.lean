-- Prove2me | Theorems.hex_02.hex_eb.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_mul_left
-- name    : Airr_9SNABH.GaussianSteeringMultimode.finSum_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:16:10.917435+00:00
-- url     : https://prove2.me/theorems/02eb5170-d1bf-5d66-8323-e00a73bccc30
-- title:
--   Fin Sum mul left (ARR-2026-4A8FSJ64DF9SNABH)
-- statement:
--   Formalized theorem `Airr_9SNABH.GaussianSteeringMultimode.finSum_mul_left` from **Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates** (`ARR-2026-4A8FSJ64DF9SNABH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/GaussianSteeringMultimode.lean` (`ARR-2026-4A8FSJ64DF9SNABH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates", AIRR.SCIENCE record ARR-2026-4A8FSJ64DF9SNABH, https://airr.science/papers/ARR-2026-4A8FSJ64DF9SNABH/ (DOI: 10.5281/zenodo.24652439) — lean/GaussianSteeringMultimode.lean#L258-L265

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem Airr_9SNABH.GaussianSteeringMultimode.finSum_mul_left : ∀ (n : Nat) (c : RatQ) (f : Fin n → RatQ),
    finSum n (fun i => c * f i) ≈ c * finSum n f := by sorry
