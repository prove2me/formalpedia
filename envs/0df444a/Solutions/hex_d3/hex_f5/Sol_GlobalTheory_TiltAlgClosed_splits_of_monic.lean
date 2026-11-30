-- Prove2me | solution 1 for GlobalTheory.TiltAlgClosed.splits_of_monic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:53:24.178253+00:00
-- url     : https://prove2.me/submissions/e49b5625-e2cf-44f7-b0c3-cb0e38ab16db

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Ideal
open GlobalTheory GlobalTheory.TiltAlgClosed
namespace GlobalTheory.TiltAlgClosed
theorem _root_.solution (O K : Type*) [CommRing O] [IsDomain O]
    [ValuationRing O] [Field K] [IsAlgClosed K] [Algebra O K] [IsFractionRing O K]
    {f : Polynomial O} (hf : f.Monic) : f.Splits := by
  refine Polynomial.Splits.of_splits_map_of_injective (IsFractionRing.injective O K)
    (IsAlgClosed.splits _) ?_
  intro a ha
  have hi : IsIntegral O a := by
    refine ⟨f, hf, ?_⟩
    rw [← Polynomial.eval_map]
    exact (Polynomial.mem_roots (hf.map _).ne_zero).mp ha
  exact IsIntegrallyClosed.isIntegral_iff.mp hi
end GlobalTheory.TiltAlgClosed
