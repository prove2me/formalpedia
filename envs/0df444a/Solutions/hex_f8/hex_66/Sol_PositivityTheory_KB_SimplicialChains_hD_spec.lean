-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.hD_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:07:51.631033+00:00
-- url     : https://prove2.me/submissions/56c4cde7-b179-4a2c-9c2b-8fff657d80e1

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Theorems.hex_ff.hex_78.Thm_PositivityTheory_KB_SimplicialChains_hbd_hbd
import Theorems.hex_17.hex_f1.Thm_PositivityTheory_KB_SimplicialChains_rho_zero
import Theorems.hex_b2.hex_3c.Thm_PositivityTheory_KB_SimplicialChains_hD_step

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
theorem _root_.solution (a : G) (n : ℕ) (c : HC G (n + 1)) :
    hbd G (n + 1) (hD a (n + 1) c) + hD a n (hbd G n c) = c - rho a (n + 1) c := by
  induction n with
  | zero =>
    refine hD_step a 0 (fun c => ?_) c
    rw [rho_zero, sub_self, hD, LinearMap.zero_apply, map_zero]
  | succ n ih =>
    refine hD_step a (n + 1) (fun c => ?_) c
    have := ih (hbd G (n + 1) c)
    rwa [hbd_hbd, map_zero, add_zero] at this
end PositivityTheory.KB.SimplicialChains
