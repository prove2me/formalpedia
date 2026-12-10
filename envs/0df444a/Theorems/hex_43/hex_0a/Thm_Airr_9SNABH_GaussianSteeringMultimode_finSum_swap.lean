-- Prove2me | Theorems.hex_43.hex_0a.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_swap
-- name    : Airr_9SNABH.GaussianSteeringMultimode.finSum_swap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:16:29.533094+00:00
-- url     : https://prove2.me/theorems/430a6807-4e57-5037-b761-f4e6514c1638
-- title:
--   Fin Sum swap (ARR-2026-4A8FSJ64DF9SNABH)
-- statement:
--   Formalized theorem `Airr_9SNABH.GaussianSteeringMultimode.finSum_swap` from **Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates** (`ARR-2026-4A8FSJ64DF9SNABH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/GaussianSteeringMultimode.lean` (`ARR-2026-4A8FSJ64DF9SNABH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates", AIRR.SCIENCE record ARR-2026-4A8FSJ64DF9SNABH, https://airr.science/papers/ARR-2026-4A8FSJ64DF9SNABH/ (DOI: 10.5281/zenodo.24652439) — lean/GaussianSteeringMultimode.lean#L276-L283

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem Airr_9SNABH.GaussianSteeringMultimode.finSum_swap : ∀ (m n : Nat) (f : Fin m → Fin n → RatQ),
    finSum m (fun i => finSum n (fun j => f i j)) ≈ finSum n (fun j => finSum m (fun i => f i j)) := by sorry
