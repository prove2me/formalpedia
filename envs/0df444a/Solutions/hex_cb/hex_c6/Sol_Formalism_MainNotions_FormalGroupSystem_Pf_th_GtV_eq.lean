-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.th_GtV_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:59:58.228816+00:00
-- url     : https://prove2.me/submissions/86be7068-fc5a-4305-9155-f106bf0092b3

import Definitions.hex_30.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TwoSumsCondition
import Definitions.hex_16.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaRestSExpVOf
import Definitions.hex_89.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThRestGcVOf
import Theorems.hex_b5.hex_b5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_ren_ren
import Theorems.hex_04.hex_fb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_ren_sum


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
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser)
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (j : ℕ) (v : X.Pl) (c c' : K0 p) :
    ea_GtV X j v c c' = ren (Sum.map (Sigma.mk v) (Sigma.mk v))
      (Gt p (Eidx (X.G.P.n' v) (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1))) c c') := by
  unfold ea_GtV Gt
  rw [th_ren_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [th_ren_ren]
  congr 1
  funext k
  fin_cases k <;> rfl
end Formalism.MainNotions.FormalGroupSystem.Pf
