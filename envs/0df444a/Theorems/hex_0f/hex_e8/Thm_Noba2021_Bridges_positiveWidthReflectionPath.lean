-- Prove2me | Theorems.hex_0f.hex_e8.Thm_Noba2021_Bridges_positiveWidthReflectionPath
-- name    : Noba2021.Bridges.positiveWidthReflectionPath
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:11:05.55755+00:00
-- url     : https://prove2.me/theorems/0fe8c601-1ca1-5c64-9e8f-b5a0f3b548b6
-- title:
--   Positive-width càdlàg reflection with post-jump support
-- statement:
--   The deterministic double reflection keeps the reserve within a positive-width interval and concentrates each regulator's Stieltjes measure on its respective post-jump boundary.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_36.hex_d5.Thm_Kyprianou_Ch08_StorageV2_cadlag_capped_skorokhod_fixed_point
import Theorems.hex_be.hex_22.Thm_Kyprianou_Ch08_StorageV2_fixed_point_regulators_post_support
import Theorems.hex_bd.hex_c5.Thm_Kyprianou_Ch08_StorageV2_fixed_point_regulators_regular
import Mathlib.Tactic
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2 Kyprianou.Ch08.StorageV2.DeterministicConstruction
set_option autoImplicit false

theorem Noba2021.Bridges.positiveWidthReflectionPath (y : ℝ → ℝ) (a : ℝ) (hy : PathHyp y a) :
    let F := Lst y a
    let G := Rst y a
    (∀ t, y t - F t + G t ∈ Icc 0 a) ∧
    ∃ U L : StieltjesFunction ℝ, (⇑U = F) ∧ (⇑L = G) ∧
      U.measure {t : ℝ | y t - F t + G t < a} = 0 ∧
      L.measure {t : ℝ | 0 < y t - F t + G t} = 0 := by sorry
