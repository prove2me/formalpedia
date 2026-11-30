-- Prove2me | solution 1 for FD1D.V5.limsup_trajectoryRMSCostFromState_le_log_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:46:29.264823+00:00
-- url     : https://prove2.me/submissions/c8a3f854-1341-492d-9f86-0b9fab10692a

import Definitions.hex_8b.hex_e8.Def_FD1D_V5_JoinedTrajectory
import Definitions.hex_a6.hex_38.Def_FD1D_V5_Balanced
import Definitions.hex_a9.hex_00.Def_FD1D_V5_Complexity
import Definitions.hex_85.hex_58.Def_FD1D_V5_Main
import Theorems.hex_b3.hex_f6.Thm_FD1D_V5_ContinuousProcess_limsup_trajectoryRMSCostFromState_le
import Theorems.hex_30.hex_4d.Thm_FD1D_V5_parameterA_cast_le_log_succ


set_option autoImplicit true
open FD1D FD1D.V5
noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology
namespace FD1D.V5
theorem _root_.solution
    {m : ℕ} (hm : 2 ≤ m) (s0 : SpatialState m) :
    Filter.limsup
        (ContinuousProcess.trajectoryRMSCostFromState m (by omega) s0)
        atTop ≤
      universalConstant * Real.log ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
  have hmpos : 0 < (m : ℝ) := by
    exact_mod_cast (show 0 < m by omega)
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog :
      0 ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ m + 1 by omega))
  have ha := parameterA_cast_le_log_succ hm
  have hscaled :
      (17 / 2 : ℝ) * (parameterA m : ℝ) ≤
        universalConstant * Real.log ((m + 1 : ℕ) : ℝ) := by
    calc
      (17 / 2 : ℝ) * (parameterA m : ℝ) ≤
          (17 / 2 : ℝ) *
            ((8000 / Real.log 2) *
              Real.log ((m + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left ha (by norm_num)
      _ = (68000 / Real.log 2) *
          Real.log ((m + 1 : ℕ) : ℝ) := by ring
      _ ≤ (72000 / Real.log 2) *
          Real.log ((m + 1 : ℕ) : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by norm_num) hlogTwo.le) hlog
      _ = universalConstant *
          Real.log ((m + 1 : ℕ) : ℝ) := rfl
  calc
    Filter.limsup
        (ContinuousProcess.trajectoryRMSCostFromState m (by omega) s0)
        atTop ≤
      (17 / 2) * (parameterA m : ℝ) / (m : ℝ) :=
      ContinuousProcess.limsup_trajectoryRMSCostFromState_le
        (by omega) s0
    _ ≤ universalConstant * Real.log ((m + 1 : ℕ) : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_right hscaled hmpos.le
end FD1D.V5
