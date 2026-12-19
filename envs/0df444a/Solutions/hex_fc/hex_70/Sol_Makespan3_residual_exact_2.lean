-- Prove2me | solution 2 for Makespan3.residual_exact
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T09:05:54.928489+00:00
-- url     : https://prove2.me/submissions/fce8ff38-0382-46ca-ab61-46c3ea8d8b4e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_99.hex_97.Def_Makespan3
import Theorems.hex_5d.hex_75.Thm_Makespan3_residual_strictBound
import Theorems.hex_fd.hex_01.Thm_Makespan3_residual_forcedLower
import Theorems.hex_df.hex_61.Thm_Makespan3_history_beats_residual
set_option autoImplicit false
open Makespan3

theorem solution : Makespan3.ResidualExact := by
  refine ⟨⟨Makespan3.residual_strictBound, Makespan3.residual_forcedLower⟩, ?_, Makespan3.history_beats_residual⟩
  intro v ⟨h1, h2, h3⟩
  by_contra hc
  push_neg at hc
  have hv : v ≤ 8019/18019 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 hv), mul_pos (by linarith : (0:ℝ) < v) (by linarith : (0:ℝ) < v), sq_nonneg (v - 445/1000)]
