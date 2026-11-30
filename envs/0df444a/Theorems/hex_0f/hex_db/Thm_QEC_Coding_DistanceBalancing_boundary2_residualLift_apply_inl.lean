-- Prove2me | Theorems.hex_0f.hex_db.Thm_QEC_Coding_DistanceBalancing_boundary2_residualLift_apply_inl
-- name    : QEC.Coding.DistanceBalancing.boundary2_residualLift_apply_inl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T07:21:01.199146+00:00
-- url     : https://prove2.me/theorems/0fdb16af-d07a-46b8-8bea-6328ba5d7ec7
-- title:
--   Distance Balancing: boundary2 residual Lift apply inl
-- statement:
--   The Distance Balancing construction uses the boundary2 residual Lift apply inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CodeReduction/DistanceBalancing/Core.lean#L1152-L1182
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CodeReduction/DistanceBalancing/Core.lean#L1152-L1182

import Definitions.hex_78.hex_a2.Def_QEC_Coding_ChainComplex_Duality
import Definitions.hex_60.hex_fc.Def_QEC_Coding_CodeReduction_Classical_Distance
import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_96.hex_df.Def_QEC_Coding_CodeReduction_DistanceBalancing_Core
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.DistanceBalancing
universe u
open scoped BigOperators
variable {xZero xOne xTwo classicalBit classicalCheck : Type u}
variable [Fintype xZero] [DecidableEq xZero]
variable [Fintype xOne] [DecidableEq xOne]
variable [Fintype xTwo] [DecidableEq xTwo]
variable [Fintype classicalBit] [DecidableEq classicalBit]
variable [Fintype classicalCheck] [DecidableEq classicalCheck]
variable (D : Data xZero xOne xTwo classicalBit classicalCheck)

theorem QEC.Coding.DistanceBalancing.boundary2_residualLift_apply_inl
    (S : Matrix classicalBit classicalCheck (ZMod 2))
    (z : Word (ZMod 2)
      (QubitIndex xOne xTwo classicalBit classicalCheck))
    (hz : z ∈ (chainComplex D).middleCycleCode.carrier)
    (hFill : ∀ a : classicalBit,
      xOneBitSlice z a ∈ (sourceChainComplex D).middleBoundaryCode.carrier)
    (x1 : xOne) (a : classicalBit) :
    boundary2 D (residualLift D S z hFill) (Sum.inl (x1, a)) = 0 := by sorry
