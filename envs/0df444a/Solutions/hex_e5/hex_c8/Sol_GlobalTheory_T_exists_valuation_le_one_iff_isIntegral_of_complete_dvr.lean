-- Prove2me | solution 1 for GlobalTheory.T.exists_valuation_le_one_iff_isIntegral_of_complete_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:33:25.035662+00:00
-- url     : https://prove2.me/submissions/6ed3acfe-c520-42fe-9713-a6c0e3b6d185

import Mathlib
import Definitions.hex_ef.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLeOneIffIsIntegralOfCompleteDvr
import Definitions.hex_3d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLeOneIffIsIntegralOfCompleteDvrStatement
import Theorems.hex_68.hex_29.Thm_GlobalTheory_valuation_le_one_iff_isIntegral_of_complete_dvr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R Ω : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field Ω] [Algebra R Ω] [Algebra.IsAlgebraic R Ω], Function.Injective (algebraMap R Ω) → ∃ v : Valuation Ω ℝ≥0, ∀ x : Ω, v x ≤ 1 ↔ IsIntegral R x := by
  first | exact @GlobalTheory.valuation_le_one_iff_isIntegral_of_complete_dvr | exact GlobalTheory.valuation_le_one_iff_isIntegral_of_complete_dvr | (intros; apply GlobalTheory.valuation_le_one_iff_isIntegral_of_complete_dvr <;> assumption)
end _root_.GlobalTheory.T
