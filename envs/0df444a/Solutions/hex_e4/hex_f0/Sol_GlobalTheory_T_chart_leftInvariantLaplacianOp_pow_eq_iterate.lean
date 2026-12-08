-- Prove2me | solution 1 for GlobalTheory.T.chart_leftInvariantLaplacianOp_pow_eq_iterate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T05:42:30.173424+00:00
-- url     : https://prove2.me/submissions/457be6f8-ec6b-4739-8fea-201e625f5543

import Mathlib
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartLeftInvariantLaplacianOpPowEqIterate
import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_20.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartLeftInvariantLaplacianOpPowEqIterateStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_8c.hex_31.Thm_GlobalTheory_HCAlpha_chart_lapOp_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot GlobalTheory.HCAlpha MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (φ : Sm E a) (g : GA E a) (n : ℕ),
    ∀ y ∈ invSet E a, chart ((lapOp E a ^ n) φ).1 g y = (lapF E a)^[n] (chart φ.1 g) y := by
  first | exact @GlobalTheory.HCAlpha.chart_lapOp_pow | exact GlobalTheory.HCAlpha.chart_lapOp_pow | (intros; apply GlobalTheory.HCAlpha.chart_lapOp_pow <;> assumption)
end _root_.GlobalTheory.T
