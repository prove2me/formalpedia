-- Prove2me | Theorems.hex_2a.hex_2a.Thm_BohrBochnerOpticalBloch_thm15_optical_bloch_gp0_Om0_factor
-- name    : BohrBochnerOpticalBloch.thm15_optical_bloch_gp0_Om0_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:35:09.585586+00:00
-- url     : https://prove2.me/theorems/2a2a216d-0328-58d0-b068-090a13cec990
-- title:
--   Thm15 optical bloch gp0 Om0 factor: Theorem 15: Exact quadratic factor P1(k) of det(G2 - k*G1) at gp = 0, Om = 0:
-- statement:
--   Theorem 15: Exact quadratic factor P1(k) of det(G2 - k*G1) at gp = 0, Om = 0:
--       factors as gd*gu*(2*k - (gd + gu))^2, proving kappa_cb(Om=0) = (gd+gu)/2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BohrBochnerOpticalBloch.thm15_optical_bloch_gp0_Om0_factor` from `lean/BohrBochnerOpticalBlochCurvature.lean` (`ARR-2026-7DPYW2H7K49S9RB2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal N-Fold Factorization, the Dual Bohr-Bochner Chiral Rectification Law, Driven Optical Bloch Curvature, and Goldilocks Over-Dephasing Windows for Non-De", AIRR.SCIENCE record ARR-2026-7DPYW2H7K49S9RB2, https://airr.science/papers/ARR-2026-7DPYW2H7K49S9RB2/ — lean/BohrBochnerOpticalBlochCurvature.lean#L160-L165

theorem BohrBochnerOpticalBloch.thm15_optical_bloch_gp0_Om0_factor (gd gu k : Int) :
    4 * gd * gu * k * k - 4 * (gd + gu) * (gd * gu) * k + gd * gu * (gd + gu) * (gd + gu) =
    gd * gu * (2 * k - (gd + gu)) * (2 * k - (gd + gu)) := by sorry
