-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.InvEig.comp_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:02:47.323681+00:00
-- url     : https://prove2.me/submissions/d325b30a-33c4-49d3-b17d-6384642c6389

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_db.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.InvEig
open Matrix
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.InvEig
theorem _root_.solution {a b c : ℕ} {e : Fin b → Fin c} (he : Function.Injective e) {f g : Fin a → Fin b}
    (h : e ∘ f = e ∘ g) : f = g := funext fun l => he (congrFun h l)
end Formalism.FourierDecayAlt.P.CutMP.InvEig
