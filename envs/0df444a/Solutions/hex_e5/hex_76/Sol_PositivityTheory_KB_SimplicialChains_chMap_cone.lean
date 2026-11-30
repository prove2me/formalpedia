-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.chMap_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:37:30.435656+00:00
-- url     : https://prove2.me/submissions/ad05c226-75bf-4255-8a24-a62ea24cd19a

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Theorems.hex_d4.hex_8b.Thm_PositivityTheory_KB_SimplicialChains_eq_of_single
import Theorems.hex_e8.hex_e0.Thm_PositivityTheory_KB_SimplicialChains_cone_single
import Theorems.hex_aa.hex_1e.Thm_PositivityTheory_KB_SimplicialChains_chMap_single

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
theorem _root_.solution (f : X → Y) (a : X) (n : ℕ) (c : HC X n) :
    chMap f (n + 1) (cone a n c) = cone (f a) n (chMap f n c) := by
  refine eq_of_single (chMap f (n + 1) ∘ₗ cone a n) (cone (f a) n ∘ₗ chMap f n) (fun t => ?_) c
  simp only [LinearMap.comp_apply, chMap_single, cone_single, Fin.comp_cons]
end PositivityTheory.KB.SimplicialChains
