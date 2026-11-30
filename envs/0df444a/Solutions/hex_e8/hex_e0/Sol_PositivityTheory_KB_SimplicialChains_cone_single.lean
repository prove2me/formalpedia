-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.cone_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:25:06.582799+00:00
-- url     : https://prove2.me/submissions/c8d44510-fc90-4045-bbfe-c059f98d44f1

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
variable {X Y Z : Type}
namespace PositivityTheory.KB.SimplicialChains
theorem _root_.solution (a : X) (n : ℕ) (t : Fin n → X) (c : ℝ) :
    cone a n (Finsupp.single t c) = Finsupp.single (Fin.cons a t : Fin (n + 1) → X) c := by
  simp [cone]
end PositivityTheory.KB.SimplicialChains
