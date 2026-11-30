-- Prove2me | solution 1 for Formalism.G0.TopsWeightFunctionBounds.term_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:13:25.634303+00:00
-- url     : https://prove2.me/submissions/1d3a293a-1a68-4a38-8974-97f247e10b74

import Definitions.hex_b2.hex_c6.Def_Formalism_SubspaceCounting_TopsChoiceSecondBound
import Definitions.hex_3a.hex_f6.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TopsChoicePartB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
open Formalism Formalism.G0 Formalism.G0.TopsWeightFunctionBounds
namespace Formalism.G0.TopsWeightFunctionBounds
theorem _root_.solution {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (P : Prop) [Decidable P] (T : Finset ℕ) (n : ℕ) :
    0 ≤ (if P then ∏ p ∈ Finset.range n, wP δ T p else 0) := by
  split_ifs
  · exact Finset.prod_nonneg (fun p _ => by unfold wP; split_ifs <;> linarith)
  · exact le_rfl
end Formalism.G0.TopsWeightFunctionBounds
