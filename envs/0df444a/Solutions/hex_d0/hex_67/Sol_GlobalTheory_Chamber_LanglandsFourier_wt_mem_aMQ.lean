-- Prove2me | solution 1 for GlobalTheory.Chamber.LanglandsFourier.wt_mem_aMQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:06:01.478076+00:00
-- url     : https://prove2.me/submissions/2957e8ef-e47b-4b92-bd4e-b953dd32ecd1

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_18.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaIntegralAlternatingSumStatement
import Definitions.hex_06.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaFunctionBoundedSupportStatement
import Definitions.hex_89.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsilonAlternatingSumZero
import Theorems.hex_67.hex_b0.Thm_GlobalTheory_Chamber_vecSpan_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.LanglandsFourier
variable {k : ℕ}
namespace GlobalTheory.Chamber.LanglandsFourier
theorem _root_.solution (P S : Finset (SV k)) (hS : S ⊆ P) {u : SV k} (hu : u ∈ P) : wt S u ∈ aMQ (aP P) S := by
  refine ⟨?_, ?_⟩
  · exact sub_mem (Submodule.subset_span ⟨u, hu, rfl⟩) (vecSpan_mono hS (Submodule.starProjection_apply_mem _ _))
  · exact Submodule.sub_starProjection_mem_orthogonal _
end GlobalTheory.Chamber.LanglandsFourier
