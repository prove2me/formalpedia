-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.W_mem_Rp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T10:10:39.787833+00:00
-- url     : https://prove2.me/submissions/45397883-41aa-440e-b5f9-813b5aed912f

import Definitions.hex_a8.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InClassOfExp
import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable (p : ℕ) [hp : Fact p.Prime] (K' : Type) [Field K'] [Algebra (K0 p) K']
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (vp : K') (x : WW p) : algebraMap (K0 p) K' (algebraMap (WW p) (K0 p) x) ∈ Rp p K' vp :=
  Subring.subset_closure (Set.mem_union_left _ ⟨x, rfl⟩)
end Formalism.MainNotions.FormalGroupSystem.Pf
