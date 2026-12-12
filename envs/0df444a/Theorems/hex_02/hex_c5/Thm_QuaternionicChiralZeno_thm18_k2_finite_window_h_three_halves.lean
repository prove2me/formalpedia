-- Prove2me | Theorems.hex_02.hex_c5.Thm_QuaternionicChiralZeno_thm18_k2_finite_window_h_three_halves
-- name    : QuaternionicChiralZeno.thm18_k2_finite_window_h_three_halves
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:49:40.478079+00:00
-- url     : https://prove2.me/theorems/02c51be0-5f2e-58b9-8837-f57c6353588d
-- title:
--   Thm18 k2 finite window h three halves: Theorem 18: Exact Finite Optimal Window Witness at h = 3/2 (scaled by 2: h_num = 3, denom = 2):
-- statement:
--   Theorem 18: Exact Finite Optimal Window Witness at h = 3/2 (scaled by 2: h_num = 3, denom = 2):
--       At g = 1/4: det(0) < 0; at g = 1: det(0) > 0; at g = 4: det(0) < 0, certifying
--       strictly negative curvature BOTH below gamma_- and above gamma_+!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuaternionicChiralZeno.thm18_k2_finite_window_h_three_halves` from `lean/QuaternionicChiralZenoCurvature.lean` (`ARR-2026-6CP940BKE88ET8R2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quaternionic Reduction, Chiral Curvature Rectification, the Hormander Escape Trichotomy, and the Coherent Quantum Zeno Curvature Deficit for Driven Lindblad Sem", AIRR.SCIENCE record ARR-2026-6CP940BKE88ET8R2, https://airr.science/papers/ARR-2026-6CP940BKE88ET8R2/ — lean/QuaternionicChiralZenoCurvature.lean#L287-L295

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem QuaternionicChiralZeno.thm18_k2_finite_window_h_three_halves :
    -- Numerator of (2*g+1)^3 - 4*(g-1)^2*(2*g+3)*(9/4) multiplied by 4^3 = 64 for g = gn/4:
    -- Let gn = 4*g, then 4*(gn+2)^3 - 9*(gn-4)^2*(gn+6) has same sign as det_Moore(k=0)!
    let f (gn : Int) : Int := 4 * (gn + 2) * (gn + 2) * (gn + 2) - 9 * (gn - 4) * (gn - 4) * (gn + 6)
    f 1 < 0 ∧ f 4 > 0 ∧ f 16 < 0 := by sorry
