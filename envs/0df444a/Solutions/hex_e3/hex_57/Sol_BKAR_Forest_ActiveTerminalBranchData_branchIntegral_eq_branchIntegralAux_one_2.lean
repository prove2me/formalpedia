-- Prove2me | solution 2 for BKAR.Forest.ActiveTerminalBranchData.branchIntegral_eq_branchIntegralAux_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:41:26.047647+00:00
-- url     : https://prove2.me/submissions/475c6af3-7006-4a18-81fa-644db0eb969d

import Definitions.hex_2d.hex_7f.Def_BKAR_OrderedRemainder
import Definitions.hex_6b.hex_2c.Def_BKAR_OrderedTerminalGrowth
import Theorems.hex_27.hex_eb.Thm_BKAR_Forest_ActiveBranchData_branchIntegral_eq_branchIntegralAux_one
import Theorems.hex_36.hex_c9.Thm_BKAR_Forest_OrderedGrowth_branchIntegral_eq_branchIntegralAux_one

set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveTerminalBranchData
variable {F : Forest V}
theorem solution
    (data : ActiveTerminalBranchData F)
    (u : F.EdgeParam → ℝ) (ρ : (Edge V → ℝ) → ℝ) :
    data.branchIntegral u ρ = data.branchIntegralAux 1 u ρ := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _
