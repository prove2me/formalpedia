-- Prove2me | Theorems.hex_02.hex_dd.Thm_YmPotentialScreening_zero_add_pure
-- name    : YmPotentialScreening.zero_add_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:26:49.643352+00:00
-- url     : https://prove2.me/theorems/02dd1548-2c5c-5a91-bfe2-f9173cfb3143
-- title:
--   Zero add pure: Pure zero-axiom Nat arithmetic helpers
-- statement:
--   Pure zero-axiom Nat arithmetic helpers
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YmPotentialScreening.zero_add_pure` from `src/lean/PotentialScreeningCerts.lean` (`ARR-2026-5X5WNY29FY9HD9T9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Static Potential Concavity, Plaquette-to-Tension Upper Bounds sigma_fund <= -ln P_d, and Universal Adjoint String Breaking sigma_adj = 0 in d", AIRR.SCIENCE record ARR-2026-5X5WNY29FY9HD9T9, https://airr.science/papers/ARR-2026-5X5WNY29FY9HD9T9/ (DOI: 10.5281/zenodo.24653395) — src/lean/PotentialScreeningCerts.lean#L15-L18

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9

open YmPotentialScreening

theorem YmPotentialScreening.zero_add_pure (n : Nat) : 0 + n = n := by sorry
