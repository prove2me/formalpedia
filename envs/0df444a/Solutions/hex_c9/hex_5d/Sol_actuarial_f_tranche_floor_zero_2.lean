-- Prove2me | solution 2 for actuarial_f_tranche_floor_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:04:13.126666+00:00
-- url     : https://prove2.me/submissions/4097f5c8-fa6e-47e6-a22c-05b510b5ef84

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_8f.hex_0e.Def_actuarial_f_trancheFloorTotal

open ActuarialUnderpinsF
theorem solution (a b : ℕ → ℝ) :
    trancheFloorTotal a b 0 = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
