-- Prove2me | Theorems.hex_43.hex_30.Thm_QEC_Coding_ExpanderCodes_PK20_liftScale_le_familyLift
-- name    : QEC.Coding.ExpanderCodes.PK20.liftScale_le_familyLift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T09:40:40.966556+00:00
-- url     : https://prove2.me/theorems/433059e8-3a91-474d-85c5-22d19c333d7b
-- title:
--   PK20: lift Scale le family Lift
-- statement:
--   The PK20 construction uses the lift Scale le family Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/AlmostLinear.lean#L985-L993
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/AlmostLinear.lean#L985-L993

import Definitions.hex_5b.hex_17.Def_QEC_Coding_BalancedProduct_PKDistance
import Definitions.hex_3d.hex_88.Def_QEC_Coding_BalancedProduct_CyclicLocality
import Definitions.hex_24.hex_df.Def_QEC_Coding_BalancedProduct_CyclicDimension
import Definitions.hex_9d.hex_f8.Def_QEC_Coding_ExpanderCodes_AlmostLinear
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ExpanderCodes QEC.Coding.ExpanderCodes.PK20
open QEC.Coding
open QEC.Coding.BalancedProduct

theorem QEC.Coding.ExpanderCodes.PK20.liftScale_le_familyLift
    (w radiusDenominator B : Nat) :
    2 * w * radiusDenominator ≤ familyLift w radiusDenominator B := by sorry
