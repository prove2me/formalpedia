-- Prove2me | Theorems.hex_23.hex_47.Thm_Ehrhart_MonomialDivergence_exists_separating_direction
-- name    : Ehrhart.MonomialDivergence.exists_separating_direction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:44.97552+00:00
-- url     : https://prove2.me/theorems/23473073-1e96-401e-a892-f1afe2ccda37
-- title:
--   Ehrhart.MonomialDivergence.exists_separating_direction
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
open Ehrhart.MonomialDivergence
open Set MeasureTheory
open scoped BigOperators ENNReal

theorem Ehrhart.MonomialDivergence.exists_separating_direction {n : ℕ}
    {K : Set (Space n)} (hconvex : Convex ℝ K)
    (hinterior : (interior K).Nonempty)
    {u : Space n} (hu : u ∉ interior K) :
    ∃ v : Space n, v ≠ 0 ∧
      ∀ y ∈ K, SupportFunction.pairing y v ≤
        SupportFunction.pairing u v := by sorry
