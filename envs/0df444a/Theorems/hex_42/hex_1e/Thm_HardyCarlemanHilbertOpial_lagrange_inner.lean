-- Prove2me | Theorems.hex_42.hex_1e.Thm_HardyCarlemanHilbertOpial_lagrange_inner
-- name    : HardyCarlemanHilbertOpial.lagrange_inner
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:38:46.274067+00:00
-- url     : https://prove2.me/theorems/421e0dbf-356c-557d-8c6d-981efa43bb4d
-- title:
--   Lagrange inner
-- statement:
--   ============================================================================ SECTION 6: Quantitative Discrete Opial-Beesack-Lasota Exact SOS Deficit Identities — 1-Endpoint Right/Left/Midpoint AND Sharp Even/Odd 2-Endpoint! (Theorems 22-26) ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HardyCarlemanHilbertOpial.lagrange_inner` from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L937-L945

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.lagrange_inner (g : Nat → Int) (c : Int) :
    ∀ n : Nat,
      sum1 (fun i => (g i - c) ^ 2) n
        = sum1 (fun i => g i ^ 2) n - 2 * c * sum1 g n + (n : Int) * c ^ 2 := by sorry
