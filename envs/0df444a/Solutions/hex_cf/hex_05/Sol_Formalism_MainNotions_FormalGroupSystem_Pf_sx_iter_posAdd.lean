-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.sx_iter_posAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:14:11.488943+00:00
-- url     : https://prove2.me/submissions/a2cd4a8d-cae5-4aec-8128-7dcfc4d46e69

import Definitions.hex_30.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TwoSumsCondition
import Definitions.hex_95.hex_cd.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_WModel
import Definitions.hex_45.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FrobeniusCongruenceWitt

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
open Formalism.InvariantFactorPaths.G7 (lgF lamF altF)
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {n' : ℕ} (x : WW p) (hx : (sigW p)^[n'] x = x) (s : Fin n') (e : ℕ) :
    (sigW p)^[(posAdd s e).val] x = (sigW p)^[s.val + e] x := by
  exact Function.IsPeriodicPt.iterate_mod_apply hx (s.val + e)
end Formalism.MainNotions.FormalGroupSystem.Pf
