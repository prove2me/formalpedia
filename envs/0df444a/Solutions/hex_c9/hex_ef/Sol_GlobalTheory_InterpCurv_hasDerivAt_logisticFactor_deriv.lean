-- Prove2me | solution 1 for GlobalTheory.InterpCurv.hasDerivAt_logisticFactor_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:07:14.263657+00:00
-- url     : https://prove2.me/submissions/600d61f4-63a4-4da0-b92c-04cda25f9100

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
import Definitions.hex_87.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightProfileDerivFormula
import Theorems.hex_a0.hex_30.Thm_GlobalTheory_InterpCurv_hasDerivAt_logisticFactor
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub
import Theorems.hex_15.hex_56.Thm_GlobalTheory_IsPshC2On_const_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpCurv
namespace GlobalTheory.InterpCurv
theorem _root_.solution (κ L v : ℝ) :
    HasDerivAt (fun w => -κ * logisticFactor κ L w * (1 - logisticFactor κ L w))
      (κ ^ 2 * logisticFactor κ L v * (1 - logisticFactor κ L v) *
        (1 - 2 * logisticFactor κ L v)) v := by
  have h := hasDerivAt_logisticFactor κ L v
  have h' : HasDerivAt (fun w => -κ * logisticFactor κ L w * (1 - logisticFactor κ L w))
      (-κ * (-κ * logisticFactor κ L v * (1 - logisticFactor κ L v)) * (1 - logisticFactor κ L v) +
        -κ * logisticFactor κ L v * (0 - -κ * logisticFactor κ L v * (1 - logisticFactor κ L v))) v :=
    (h.const_mul (-κ)).mul ((hasDerivAt_const v (1:ℝ)).sub h)
  exact h'.congr_deriv (by ring)
end GlobalTheory.InterpCurv
