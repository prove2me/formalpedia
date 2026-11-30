-- Prove2me | solution 1 for GlobalTheory.LKMid.psiR_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:55:32.736642+00:00
-- url     : https://prove2.me/submissions/b4cb964a-d27c-488e-b441-c92127e4471c

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_11.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKMid
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.LKMid
theorem _root_.solution (G : HTGroup p) (v : InfinitePlace G.F) (r : ℝ) (c : G.C) :
    G.psiR v (r ⊗ₜ c) = r • G.psi v c := by
  rw [Algebra.smul_def]
  first
    | (unfold HTGroup.psiR; erw [Algebra.TensorProduct.lift_tmul]; rfl)
    | exact Algebra.TensorProduct.lift_tmul _ _ _ r c
end GlobalTheory.LKMid
