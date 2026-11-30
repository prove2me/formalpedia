-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.cr_aeval_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:38:41.492971+00:00
-- url     : https://prove2.me/submissions/02c58a1c-7b33-4d28-98f6-f5802677cd94

import Definitions.hex_1c.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrRootMem
import Definitions.hex_a5.hex_8d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrAevalStable
import Theorems.hex_bc.hex_8e.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_aeval_mod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (T : Module.End K V) (a : K) (x : V) (hx : T x = a • x) (q : K[X]) :
    aeval T q x = q.eval a • x := by
  have h := cr_aeval_mod T ⊥ (fun y hy => by
      rw [Submodule.mem_bot] at hy ⊢; rw [hy, map_zero]) a x
    (by rw [hx, sub_self]; exact Submodule.zero_mem _) q
  rw [Submodule.mem_bot, sub_eq_zero] at h
  exact h
end Formalism.MainNotions.G.GLWeightTheory
