-- Prove2me | Theorems.hex_38.hex_fb.Thm_Helfgott_etaPlus_gaussian_decay
-- name    : Helfgott.etaPlus_gaussian_decay
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T13:36:22.379482+00:00
-- url     : https://prove2.me/theorems/38fbb5ff-e8b4-5c4b-936f-d1f7ac3fa0c4
-- title:
--   Etaplus gaussian decay
-- statement:
--   For t >= 0 the smoothing eta_plus decays Gaussianly: |eta_plus(t)| <= (2400/pi) t e^{-t^2/2}. This multiplies the bound |h_200(t)| <= 2400/pi for the band-limited kernel by |t| and by e^{-t^2/2}.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/Helfgott/Decay.lean:  abs_etaPlus_le

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings

namespace Helfgott

theorem etaPlus_gaussian_decay {t : ℝ} (ht : 0 ≤ t) :
    |etaPlus t| ≤ 2400 / Real.pi * t * Real.exp (-(t ^ 2) / 2) := by sorry

end Helfgott
