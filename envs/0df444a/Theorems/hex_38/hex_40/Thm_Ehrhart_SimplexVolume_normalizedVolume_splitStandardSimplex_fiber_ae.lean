-- Prove2me | Theorems.hex_38.hex_40.Thm_Ehrhart_SimplexVolume_normalizedVolume_splitStandardSimplex_fiber_ae
-- name    : Ehrhart.SimplexVolume.normalizedVolume_splitStandardSimplex_fiber_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:46.631058+00:00
-- url     : https://prove2.me/theorems/3840d3b8-bed6-4099-af1c-8248713078e0
-- title:
--   Ehrhart.SimplexVolume.normalizedVolume_splitStandardSimplex_fiber_ae
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | EhrhartVolumeInequality | external Lean 4.33.1 validation; bundle SHA256 7150ea60aef8441515028279454832b05d0f964f3966505d147b2c1d8afe9763

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.SimplexVolume
open Set MeasureTheory
open scoped BigOperators ENNReal Pointwise

theorem Ehrhart.SimplexVolume.normalizedVolume_splitStandardSimplex_fiber_ae (n : ℕ) :
    (fun t : ℝ => normalizedVolume
      (Prod.mk t ⁻¹' splitStandardSimplex n)) =ᵐ[volume]
        (Set.Icc (0 : ℝ) 1).indicator
          (fun t => (1 - t) ^ n *
            normalizedVolume (standardSimplex n)) := by sorry
