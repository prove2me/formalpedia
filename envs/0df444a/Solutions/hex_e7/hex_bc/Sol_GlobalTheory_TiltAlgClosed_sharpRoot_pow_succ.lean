-- Prove2me | solution 1 for GlobalTheory.TiltAlgClosed.sharpRoot_pow_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:04:32.419249+00:00
-- url     : https://prove2.me/submissions/b62b58e1-3868-4b31-85b2-c6369545d096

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
variable {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : O)] [IsAdicComplete (span {(p : O)}) O]
omit [IsDomain O] [ValuationRing O]
namespace GlobalTheory.TiltAlgClosed
theorem _root_.solution (x : PreTilt O p) (n : ℕ) :
    sharpRoot x (n + 1) ^ p = sharpRoot x n := by
  rw [sharpRoot, sharpRoot, Function.iterate_succ_apply', ← map_pow, ← frobenius_def,
    frobenius_apply_frobeniusEquiv_symm]
end GlobalTheory.TiltAlgClosed
