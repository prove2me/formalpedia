-- Prove2me | Theorems.hex_45.hex_d0.Thm_Airr_9SNABH_GaussianSteeringMultimode_complement_projector_laws
-- name    : Airr_9SNABH.GaussianSteeringMultimode.complement_projector_laws
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:17:17.801629+00:00
-- url     : https://prove2.me/theorems/45d03dae-d409-593d-a670-e457d4d8fd53
-- title:
--   Complement projector laws: Theorem 3.1(ii): General Projection Algebra — for ANY matrices B ∈ Q^{M×m} and Ginv ∈ Q^{m×m}
-- statement:
--   Theorem 3.1(ii): General Projection Algebra — for ANY matrices B ∈ Q^{M×m} and Ginv ∈ Q^{m×m}
--       such that Ginv^T = Ginv and (B^T B) * Ginv = I_m, the matrix P = I_M - B * Ginv * B^T
--       is AUTOMATICALLY symmetric (P^T = P), idempotent (P^2 = P), and has exact trace M - m!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9SNABH.GaussianSteeringMultimode.complement_projector_laws` from `lean/GaussianSteeringMultimode.lean` (`ARR-2026-4A8FSJ64DF9SNABH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates", AIRR.SCIENCE record ARR-2026-4A8FSJ64DF9SNABH, https://airr.science/papers/ARR-2026-4A8FSJ64DF9SNABH/ (DOI: 10.5281/zenodo.24652439) — lean/GaussianSteeringMultimode.lean#L796-L941

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem Airr_9SNABH.GaussianSteeringMultimode.complement_projector_laws {M m : Nat} (B : MatQ M m) (Ginv : MatQ m m)
    (hSym : matTrans Ginv ≈ₘ Ginv)
    (hInv : matMul (matMul (matTrans B) B) Ginv ≈ₘ matId m) :
    let Q := matMul (matMul B Ginv) (matTrans B)
    let P := matSub (matId M) Q
    (matTrans Q ≈ₘ Q) ∧
    (matMul Q Q ≈ₘ Q) ∧
    (matTrace Q ≈ RatQ.ofInt (m : Int)) ∧
    (matTrans P ≈ₘ P) ∧
    (matMul P P ≈ₘ P) ∧
    (matTrace P ≈ RatQ.ofInt ((M : Int) - (m : Int))) := by sorry
