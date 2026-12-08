-- Prove2me | Theorems.hex_06.hex_68.Thm_ImaginaryBiluLinial_thm2_imaginary_2cycle_matching_weight
-- name    : ImaginaryBiluLinial.thm2_imaginary_2cycle_matching_weight
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T18:23:51.856582+00:00
-- url     : https://prove2.me/theorems/06682d9a-20db-5634-bad3-cc20b0432eca
-- title:
--   Thm2 imaginary 2cycle matching weight: Theorem 2 (Godsil-Gutman Imaginary 2-Cycle Matching Weight)
-- statement:
--   Theorem 2 (Godsil-Gutman Imaginary 2-Cycle Matching Weight).
--     In `det(x*I - i*S)`, every 2-cycle `(u, v)` contributes `(-1) * (-i*s) * (+i*s) = -1`
--     for `s in {1, -1}`, matching the sign of `(-1)^|M|` in the matching polynomial `mu_G(x)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImaginaryBiluLinial.thm2_imaginary_2cycle_matching_weight` from `src/lean/ImaginaryBiluLinialCore.lean` (`ARR-2026-6Y8RXZETTK8HTT8B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Parity-Refined Spectral-Radius Floors, Four-Class Mod-4 Duality Between {+-1} and {+-i} Connections, and the Complex Rescue of Bilu-Linial", AIRR.SCIENCE record ARR-2026-6Y8RXZETTK8HTT8B, https://airr.science/papers/ARR-2026-6Y8RXZETTK8HTT8B/ (DOI: 10.5281/zenodo.24731769) â€” src/lean/ImaginaryBiluLinialCore.lean#L71-L78

import Definitions.hex_84.hex_ee.Def_ImaginaryBiluLinialCore_8HTT8B

open ImaginaryBiluLinial ImaginaryBiluLinial.ZGauss ImaginaryBiluLinial.SkewAlg

theorem ImaginaryBiluLinial.thm2_imaginary_2cycle_matching_weight (s : Int) (hs : s = 1 ∨ s = -1) :
    ZGauss.mul ⟨-1, 0⟩ (ZGauss.mul ⟨0, -s⟩ ⟨0, s⟩) = ⟨-1, 0⟩ := by sorry
