-- Prove2me | Theorems.hex_10.hex_00.Thm_Airr_86VV0F_OV97_repeated_eigenvalue_c2_dominance
-- name    : Airr_86VV0F.OV97.repeated_eigenvalue_c2_dominance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:36:25.661513+00:00
-- url     : https://prove2.me/theorems/100061af-d30a-5a27-b6c3-11bc0b5bb156
-- title:
--   Repeated eigenvalue c2 dominance: Theorem 3.2(c) Master Repeated-Eigenvalue d_(2,2) Dominance with Explicit Nonnegative Excess
-- statement:
--   Theorem 3.2(c) Master Repeated-Eigenvalue d_(2,2) Dominance with Explicit Nonnegative Excess.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_86VV0F.OV97.repeated_eigenvalue_c2_dominance` from `lean/OV97HermiteBiehlerPluckerAsymptotics.lean` (`ARR-2026-04C7MDBTPZ86VV0F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrela", AIRR.SCIENCE record ARR-2026-04C7MDBTPZ86VV0F, https://airr.science/papers/ARR-2026-04C7MDBTPZ86VV0F/ — lean/OV97HermiteBiehlerPluckerAsymptotics.lean#L620-L684

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem Airr_86VV0F.OV97.repeated_eigenvalue_c2_dominance
    (α β c K4P q12 Usum Vsum : Int)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hK : 0 ≤ K4P) (hq : 0 ≤ q12)
    (hU : 2 * K4P ≤ Usum) (hV : 2 * K4P ≤ Vsum) :
    let K4Y := (α - c) * (α - c) * ((β - c) * (β - c)) * K4P
    let C2Phi2 := (α - c) * (α - c) * (α + c) * (β * β + c * c) * Usum +
                  (β - c) * (β - c) * (β + c) * (α * α + c * c) * Vsum +
                  2 * (c * c) * q12 * ((α - β) * (α - β)) * (α + β)
    let excess := 2 * (c * c) * q12 * ((α - β) * (α - β)) * (α + β) +
                  4 * c * K4P * (β * ((α - c) * (α - c)) * (α + c) +
                                 α * ((β - c) * (β - c)) * (β + c))
    2 * (α + β + 2 * c) * K4Y + excess ≤ C2Phi2 ∧ 0 ≤ excess := by sorry
