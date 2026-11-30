-- Prove2me | Theorems.hex_2e.hex_56.Thm_QEC_Coding_DistanceBalancing_sliceRemainder_apply_inl
-- name    : QEC.Coding.DistanceBalancing.sliceRemainder_apply_inl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T07:18:16.836679+00:00
-- url     : https://prove2.me/theorems/2e564298-c748-4c9c-aea0-1b227d2df056
-- title:
--   Distance Balancing: slice Remainder apply inl
-- statement:
--   The Distance Balancing construction uses the slice Remainder apply inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CodeReduction/DistanceBalancing/Core.lean#L1057-L1066
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CodeReduction/DistanceBalancing/Core.lean#L1057-L1066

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

theorem QEC.Coding.DistanceBalancing.sliceRemainder_apply_inl
    (z : Word (ZMod 2)
      (QubitIndex xOne xTwo classicalBit classicalCheck))
    (hFill : ∀ a : classicalBit,
      xOneBitSlice z a ∈ (sourceChainComplex D).middleBoundaryCode.carrier)
    (x1 : xOne) (a : classicalBit) :
    sliceRemainder D z hFill (Sum.inl (x1, a)) = 0 := by sorry
