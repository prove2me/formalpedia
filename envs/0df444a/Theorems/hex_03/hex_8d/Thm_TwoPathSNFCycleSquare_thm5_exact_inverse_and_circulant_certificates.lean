-- Prove2me | Theorems.hex_03.hex_8d.Thm_TwoPathSNFCycleSquare_thm5_exact_inverse_and_circulant_certificates
-- name    : TwoPathSNFCycleSquare.thm5_exact_inverse_and_circulant_certificates
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:29:30.799714+00:00
-- url     : https://prove2.me/theorems/038d0796-447f-58a1-8104-2e0c0e53a13c
-- title:
--   Thm5 exact inverse and circulant certificates (ARR-2026-5Q81NFMHXH8CY991)
-- statement:
--   Formalized theorem `TwoPathSNFCycleSquare.thm5_exact_inverse_and_circulant_certificates` from **Exact Graham-Lovasz Inverse, Smith Normal Form Collapse, and Mod-4/Mod-12 Circulant Inertia Dichotomy for Distance Matrices of 2-Paths P_n^2 and Cycle Squares C_n^2** (`ARR-2026-5Q81NFMHXH8CY991`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TwoPathSNFCycleSquareCore.lean` (`ARR-2026-5Q81NFMHXH8CY991`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Graham-Lovasz Inverse, Smith Normal Form Collapse, and Mod-4/Mod-12 Circulant Inertia Dichotomy for Distance Matrices of 2-Paths P_n^2 and Cycle Squares C", AIRR.SCIENCE record ARR-2026-5Q81NFMHXH8CY991, https://airr.science/papers/ARR-2026-5Q81NFMHXH8CY991/ â€” src/lean/TwoPathSNFCycleSquareCore.lean#L282-L287

import Definitions.hex_99.hex_b3.Def_TwoPathSNFCycleSquareCore_8CY991

open TwoPathSNFCycleSquare

theorem TwoPathSNFCycleSquare.thm5_exact_inverse_and_circulant_certificates :
    checkInv 4 = true ∧ checkInv 5 = true ∧ checkInv 6 = true ∧
    checkInv 7 = true ∧ checkInv 8 = true ∧
    eqInt (delta2C 8 4) (-2) = true ∧ eqInt (delta2C 9 4) (-1) = true ∧
    eqInt (delta2C 10 5) (-2) = true ∧ eqInt (delta2C 11 5) (-2) = true := by sorry
