-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas.Sim.self_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:22:25.306228+00:00
-- url     : https://prove2.me/submissions/3faf6519-14a3-47e8-824d-d9ebba213652

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_9c.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_SumIccEqRange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas
variable {Kc : Type} [Field Kc] (Oc : Subring Kc) (π : Kc)
variable {Oc π}
namespace Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas
namespace Sim
theorem _root_.solution (k : ℤ) : Sim Oc π (π ^ k) k :=
  ⟨1, one_mem _, by rw [inv_one]; exact one_mem _, (one_mul _).symm⟩
end Sim
end Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas
