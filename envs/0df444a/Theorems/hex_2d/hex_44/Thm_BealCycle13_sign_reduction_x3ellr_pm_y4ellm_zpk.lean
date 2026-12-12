-- Prove2me | Theorems.hex_2d.hex_44.Thm_BealCycle13_sign_reduction_x3ellr_pm_y4ellm_zpk
-- name    : BealCycle13.sign_reduction_x3ellr_pm_y4ellm_zpk
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:39:45.709229+00:00
-- url     : https://prove2.me/theorems/2d441855-6bfe-58e5-83fa-17b23f6605ae
-- title:
--   Sign reduction x3ellr pm y4ellm zpk
-- statement:
--   ! ### Theorem 7: Universal Sign Absorption for x^{3*ell*r} +- y^{4*ell*m} = z^{p*k} (ALL r, m >= 1, EVEN OR ODD r!)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BealCycle13.sign_reduction_x3ellr_pm_y4ellm_zpk` from `lean/BealCycle13.lean` (`ARR-2026-4XDNMHVE589DNBNQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Sophie Germain Double-Supersingularity Collapse for Generalized Fermat-Beal Equations x^{3*ell*r} +- y^{4*ell*m} = z^p: Complete Unconditional Resolution Ac", AIRR.SCIENCE record ARR-2026-4XDNMHVE589DNBNQ, https://airr.science/papers/ARR-2026-4XDNMHVE589DNBNQ/ — lean/BealCycle13.lean#L258-L285

import Definitions.hex_a8.hex_79.Def_BealCycle13_9DNBNQ

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle13

theorem BealCycle13.sign_reduction_x3ellr_pm_y4ellm_zpk
    (x y z : Int) (ell r m k p : Nat) (hell_odd : ell % 2 = 1) (hp_odd : p % 2 = 1) :
    (x ^ (3 * ell * r) + y ^ (4 * ell * m) = z ^ (p * k) →
      (x ^ r) ^ (3 * ell) + (y ^ m) ^ (4 * ell) = (z ^ k) ^ p) ∧
    (x ^ (3 * ell * r) - y ^ (4 * ell * m) = z ^ (p * k) →
      (-(x ^ r)) ^ (3 * ell) + (y ^ m) ^ (4 * ell) = (-(z ^ k)) ^ p) := by sorry
