-- Prove2me | Theorems.hex_22.hex_57.Thm_BohrBochnerOpticalBloch_thm14_optical_bloch_su2_immunity
-- name    : BohrBochnerOpticalBloch.thm14_optical_bloch_su2_immunity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:35:03.339489+00:00
-- url     : https://prove2.me/theorems/2257c6d3-acdc-58a9-a877-661de4201655
-- title:
--   Thm14 optical bloch su2 immunity: Theorem 14: Exact SU(2) Rabi-immunity point of Optical Bloch Equations:
-- statement:
--   Theorem 14: Exact SU(2) Rabi-immunity point of Optical Bloch Equations:
--       All Rabi couplings vanish simultaneously iff gd = gu and gd = 2*gp.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BohrBochnerOpticalBloch.thm14_optical_bloch_su2_immunity` from `lean/BohrBochnerOpticalBlochCurvature.lean` (`ARR-2026-7DPYW2H7K49S9RB2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal N-Fold Factorization, the Dual Bohr-Bochner Chiral Rectification Law, Driven Optical Bloch Curvature, and Goldilocks Over-Dephasing Windows for Non-De", AIRR.SCIENCE record ARR-2026-7DPYW2H7K49S9RB2, https://airr.science/papers/ARR-2026-7DPYW2H7K49S9RB2/ — lean/BohrBochnerOpticalBlochCurvature.lean#L154-L158

theorem BohrBochnerOpticalBloch.thm14_optical_bloch_su2_immunity (gd gu gp : Int) :
    (gd - 2 * gp = 0 /\ gd - gu = 0 /\ 2 * gp - gu = 0) <-> (gd = gu /\ gd = 2 * gp) := by sorry
