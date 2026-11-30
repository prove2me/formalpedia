-- Prove2me | solution 1 for GlobalTheory.Eis.Conv.continuous_uni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:15:37.954945+00:00
-- url     : https://prove2.me/submissions/99627d25-58ec-455d-8e1c-fa8de7e802bc

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {E A : Type} [Field E] [CommRing A] [Nontrivial A] (j : E →+* A) {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] [DecidableEq ι] (e : n ⊕ n ≃ ι)
variable [TopologicalSpace A] [IsTopologicalRing A]
omit [Nontrivial A]
namespace GlobalTheory.Eis.Conv
theorem _root_.solution : Continuous (uni (A := A) e) :=
  Units.continuous_iff.2 ⟨(continuous_const.matrix_fromBlocks continuous_id continuous_const
    continuous_const).matrix_submatrix _ _, (continuous_const.matrix_fromBlocks continuous_neg continuous_const
    continuous_const).matrix_submatrix _ _⟩
end GlobalTheory.Eis.Conv
