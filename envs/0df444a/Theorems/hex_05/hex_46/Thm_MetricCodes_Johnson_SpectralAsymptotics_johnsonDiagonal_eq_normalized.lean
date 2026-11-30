-- Prove2me | Theorems.hex_05.hex_46.Thm_MetricCodes_Johnson_SpectralAsymptotics_johnsonDiagonal_eq_normalized
-- name    : MetricCodes.Johnson.SpectralAsymptotics.johnsonDiagonal_eq_normalized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:27.636998+00:00
-- url     : https://prove2.me/theorems/0546b465-5252-40db-b10a-bfc24ae37a25
-- title:
--   MetricCodes.Johnson.SpectralAsymptotics.johnsonDiagonal_eq_normalized
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
open MetricCodes
open MetricCodes.Johnson
open MetricCodes.Johnson.SpectralAsymptotics
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped BigOperators Topology
open MetricCodes.Johnson.Asymptotics

theorem MetricCodes.Johnson.SpectralAsymptotics.johnsonDiagonal_eq_normalized
    (n w p q j : ℕ)
    (hn : 0 < n) (hw : 0 < w) (hwn : w < n)
    (hj : 0 < MetricCodes.johnsonJ n j) :
    MetricCodes.johnsonDiagonal n w p q j =
      normalizedDiagonal
        (MetricCodes.johnsonJ1 w p / (n : ℝ))
        (MetricCodes.johnsonJ2 n w q / (n : ℝ))
        (MetricCodes.johnsonJ n j / (n : ℝ))
        (MetricCodes.johnsonM n w / (n : ℝ))
        ((1 : ℝ) / (n : ℝ))
        ((w : ℝ) / (n : ℝ))
        (((n - w : ℕ) : ℝ) / (n : ℝ)) := by sorry
