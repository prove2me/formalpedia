-- Prove2me | Theorems.hex_35.hex_be.Thm_ChalmersZiegler2026_correction_identity
-- name    : ChalmersZiegler2026.correction_identity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:29:17.67781+00:00
-- url     : https://prove2.me/theorems/35be8a39-66c6-58e9-9e96-96d600a84519
-- title:
--   Contribution of the two correction coordinates
-- statement:
--   For sigma >= 0 and sign values at two points satisfying a b = c d, the coordinates 4 sigma g_+ and 4 sigma g_- contribute sigma((Delta a - Delta b)^2 + (Delta c + Delta d)^2).
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Proof of Proposition 2.1

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem correction_identity (σ a b c d a' b' c' d' : ℝ) (hσ : 0 ≤ σ)
    (ha : IsSign a) (hb : IsSign b) (hc : IsSign c) (hd : IsSign d) (h : a * b = c * d)
    (ha' : IsSign a') (hb' : IsSign b') (hc' : IsSign c') (hd' : IsSign d')
    (h' : a' * b' = c' * d') :
    |4 * σ * ((a - b + (c + d)) / 2) - 4 * σ * ((a' - b' + (c' + d')) / 2)|
      + |4 * σ * ((a - b - (c + d)) / 2) - 4 * σ * ((a' - b' - (c' + d')) / 2)|
      = σ * (((a - a') - (b - b')) ^ 2 + ((c - c') + (d - d')) ^ 2) := by
  sorry

end ChalmersZiegler2026
