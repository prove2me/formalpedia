-- Prove2me | solution 1 for GlobalTheory.RealWeil.weightOp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T19:50:13.518256+00:00
-- url     : https://prove2.me/submissions/4a9d707c-d78a-44ea-a59b-ff4796ff20ec

import Mathlib
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedLineDerivMemWeylAlg
import Theorems.hex_5b.hex_9c.Thm_GlobalTheory_RealWeil_dRho_mem_weylAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap LineDeriv Matrix
open scoped Real RealInnerProductSpace ContDiff FourierTransform
open GlobalTheory GlobalTheory.RealWeil
variable {l : Type} [Fintype l]
variable [DecidableEq l]
namespace GlobalTheory.RealWeil
theorem _root_.solution : weightOp l ∈ weylAlg l :=
  sub_mem (one_mem _) (Subalgebra.smul_mem _ (sum_mem fun _ _ => mul_mem (dRho_mem_weylAlg _) (dRho_mem_weylAlg _)) _)
end GlobalTheory.RealWeil
