-- Prove2me | Theorems.hex_30.hex_d6.Thm_FrontierF135_halved_basis_coord_recon
-- name    : FrontierF135.halved_basis_coord_recon
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:26:31.814626+00:00
-- url     : https://prove2.me/theorems/30d61a5d-742b-53f6-a878-bae3e25d3f98
-- title:
--   Halved basis coord recon: 8. Basis representation of 2*e_d inside HQ_d: (e_0 + e_{d-1}) + (e_1 + e_{d-1}) - (e_0 + e_1) = 2*e_{d-1}
-- statement:
--   8. Basis representation of 2*e_d inside HQ_d: (e_0 + e_{d-1}) + (e_1 + e_{d-1}) - (e_0 + e_1) = 2*e_{d-1}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF135.halved_basis_coord_recon` from `src/lean/HalvedFoldedCubesSNFCore.lean` (`ARR-2026-5RDX85B6MX8MXRD6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Halved Hypercubes 1/2 Q_d and Folded Hypercubes FQ_d: Exponential Nullity Collapse vs. Closed-Form Walsh-Hadamard Nonsingularity", AIRR.SCIENCE record ARR-2026-5RDX85B6MX8MXRD6, https://airr.science/papers/ARR-2026-5RDX85B6MX8MXRD6/ â€” src/lean/HalvedFoldedCubesSNFCore.lean#L69-L70

theorem FrontierF135.halved_basis_coord_recon (e0 e1 ed : Int) :
    (e0 + ed) + (e1 + ed) - (e0 + e1) = 2 * ed := by sorry
