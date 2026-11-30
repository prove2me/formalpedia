-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.hD_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:23:42.365107+00:00
-- url     : https://prove2.me/submissions/04b5dcdd-8cd7-4aa5-971c-a0c8bb5326e2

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
variable {G : Type} [Group G]
namespace PositivityTheory.KB.SimplicialChains
theorem _root_.solution (a : G) (n : ℕ) (t : Fin (n + 1) → G) :
    hD a (n + 1) (Finsupp.single t 1) =
      cone (t 0) (n + 1) (Finsupp.single t 1 - rho a (n + 1) (Finsupp.single t 1)
        - hD a n (hbd G n (Finsupp.single t 1))) := by
  rw [hD, Finsupp.linearCombination_single, one_smul]
end PositivityTheory.KB.SimplicialChains
