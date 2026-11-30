-- Prove2me | Theorems.hex_45.hex_1a.Thm_QEC_Coding_BalancedProduct_PKDistance_cyclicShift_cyclicShift
-- name    : QEC.Coding.BalancedProduct.PKDistance.cyclicShift_cyclicShift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T06:59:17.982193+00:00
-- url     : https://prove2.me/theorems/451a5499-1a1a-465e-b8bd-ba27595c8a10
-- title:
--   PKDistance: cyclic Shift cyclic Shift
-- statement:
--   The PKDistance construction uses the cyclic Shift cyclic Shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L452-L460
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L452-L460

import Definitions.hex_79.hex_60.Def_QEC_Coding_BalancedProduct_HorizontalSubsystem
import Definitions.hex_46.hex_cc.Def_QEC_Coding_BalancedProduct_LiftedProductDuality
import Definitions.hex_48.hex_79.Def_QEC_Coding_BalancedProduct_TannerExpansion
import Definitions.hex_60.hex_fc.Def_QEC_Coding_CodeReduction_Classical_Distance
import Definitions.hex_19.hex_6a.Def_QEC_Coding_FiberBundle_CohomologyRepresentatives
import Definitions.hex_d5.hex_2d.Def_QEC_Coding_FiberBundle_HomologyRepresentatives
import Definitions.hex_5b.hex_17.Def_QEC_Coding_BalancedProduct_PKDistance
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.PKDistance
open QEC.Coding
universe u v w

theorem QEC.Coding.BalancedProduct.PKDistance.cyclicShift_cyclicShift
    {I : Type u} {G : Type v} [Group G]
    (s t : G) (z : Word (ZMod 2) (I × G)) :
    cyclicShift s (cyclicShift t z) = cyclicShift (t * s) z := by sorry
