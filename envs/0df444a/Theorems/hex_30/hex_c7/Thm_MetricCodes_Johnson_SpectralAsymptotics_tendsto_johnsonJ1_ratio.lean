-- Prove2me | Theorems.hex_30.hex_c7.Thm_MetricCodes_Johnson_SpectralAsymptotics_tendsto_johnsonJ1_ratio
-- name    : MetricCodes.Johnson.SpectralAsymptotics.tendsto_johnsonJ1_ratio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:27.636998+00:00
-- url     : https://prove2.me/theorems/30c77951-25d6-405f-8e43-b1d79d8d5068
-- title:
--   MetricCodes.Johnson.SpectralAsymptotics.tendsto_johnsonJ1_ratio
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

theorem MetricCodes.Johnson.SpectralAsymptotics.tendsto_johnsonJ1_ratio
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto
      (fun n : ℕ =>
        MetricCodes.johnsonJ1 (shellWeight a n) (supportDegree b n) /
          (n : ℝ))
      atTop (nhds (a / 2 - b)) := by sorry
