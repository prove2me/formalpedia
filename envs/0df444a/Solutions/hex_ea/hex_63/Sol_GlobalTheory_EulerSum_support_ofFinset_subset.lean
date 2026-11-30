-- Prove2me | solution 1 for GlobalTheory.EulerSum.support_ofFinset_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:18:59.93409+00:00
-- url     : https://prove2.me/submissions/bfed73d5-0f5b-4734-b4d3-7ebc05644758

import Mathlib
import Definitions.hex_66.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTupleProdOfSummableNormComplex
import Definitions.hex_a9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumExpNegAbsIntLtTop
import Definitions.hex_35.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdTsumEqTsumIndicatorEnnreal
import Theorems.hex_ac.hex_1e.Thm_GlobalTheory_EulerSum_ofFinset_apply_of_notMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.EulerSum
variable {I X : Type} [Zero X]
namespace GlobalTheory.EulerSum
theorem _root_.solution (S : Finset I) (y : S → X) : (ofFinset S y).support ⊆ S := by
  intro i hi
  by_contra h
  exact (Finsupp.mem_support_iff.1 hi) (ofFinset_apply_of_notMem S y h)
end GlobalTheory.EulerSum
