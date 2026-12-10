-- Prove2me | Theorems.hex_0e.hex_a4.Thm_YmPotentialScreening_local_plaquette_and_screening_coeff
-- name    : YmPotentialScreening.local_plaquette_and_screening_coeff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:28:48.94193+00:00
-- url     : https://prove2.me/theorems/0ea4bd5d-45f6-5bfa-b100-c8c5931a8234
-- title:
--   Local plaquette and screening coeff: Theorem 2: Exact local spatial plaquette count touching a single (2,3)-plaquette p_0 in
-- statement:
--   Theorem 2: Exact local spatial plaquette count touching a single (2,3)-plaquette p_0 in
--       dimension d = m + 3 >= 3: N_loc = 1 + 4 * (2*(d - 2) - 1) = 8*m + 5 (= 8*d - 19),
--       and total adjoint screening exponent coefficient 4 * N_loc + 8 = 32*m + 28 (= 32*d - 68).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YmPotentialScreening.local_plaquette_and_screening_coeff` from `src/lean/PotentialScreeningCerts.lean` (`ARR-2026-5X5WNY29FY9HD9T9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Static Potential Concavity, Plaquette-to-Tension Upper Bounds sigma_fund <= -ln P_d, and Universal Adjoint String Breaking sigma_adj = 0 in d", AIRR.SCIENCE record ARR-2026-5X5WNY29FY9HD9T9, https://airr.science/papers/ARR-2026-5X5WNY29FY9HD9T9/ (DOI: 10.5281/zenodo.24653395) — src/lean/PotentialScreeningCerts.lean#L92-L103

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9

open YmPotentialScreening

theorem YmPotentialScreening.local_plaquette_and_screening_coeff (m : Nat) :
    1 + 4 * (2 * m + 1) = 8 * m + 5 ∧
    4 * (8 * m + 5) + 8 = 32 * m + 28 := by sorry
