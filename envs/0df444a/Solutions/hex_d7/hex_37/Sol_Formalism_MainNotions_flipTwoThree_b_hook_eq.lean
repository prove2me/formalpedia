-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_hook_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:10:29.162147+00:00
-- url     : https://prove2.me/submissions/5c9653a3-a9cc-4a26-86a3-be07dbc962be

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {N : ℕ} (nu : Fin N → ℚ) (h : ∀ i, 0 ≤ ⌊nu i⌋) :
    hook nu = Formalism.LogVandermondeBounds.flipTwoThree.hookF (fun i => ⌊nu i⌋.toNat) := by
  unfold hook Formalism.LogVandermondeBounds.flipTwoThree.hookF
  congr 1
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [Int.toNat_of_nonneg (h i), Int.toNat_of_nonneg (h j)]
end Formalism.MainNotions.flipTwoThree
