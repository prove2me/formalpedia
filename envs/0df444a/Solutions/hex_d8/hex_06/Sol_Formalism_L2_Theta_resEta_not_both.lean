-- Prove2me | solution 1 for Formalism.L2.Theta.resEta_not_both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:14:06.830724+00:00
-- url     : https://prove2.me/submissions/46e4897b-3093-4cac-bcdb-fe7120559e8a

import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {χ χ' : (AE D)ˣ →* Circle} {n m : ℕ}
namespace Formalism.L2.Theta
theorem _root_.solution (h0 : ResEta D χ 0) (h1 : ResEta D χ 1) : False := by
  obtain ⟨η, hη⟩ := h0.1
  apply hη.2.2.2
  refine MonoidHom.ext fun a => ?_
  have e0 := h0.2 η hη a
  have e1 := h1.2 η hη a
  rw [pow_zero] at e0
  rw [pow_one] at e1
  rw [MonoidHom.one_apply, ← e1, e0]
end Formalism.L2.Theta
