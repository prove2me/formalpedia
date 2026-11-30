-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.AFTransport.trA_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:25:18.269016+00:00
-- url     : https://prove2.me/submissions/4470624c-88ce-4eb5-a8da-9021ebe0f655

import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_a6.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_AFTransport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.AFTransport
open Formalism.BasicNotions
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.GlobalTheoryTheory.AFTransport
theorem _root_.solution (x : X.B.I.E) (c : Formalism.MainNotions.S.Af X.B.I.F) :
    trA X (x ⊗ₜ[X.B.I.F] c) = Algebra.trace X.B.I.F X.B.I.E x • c := rfl
end Formalism.L2.GlobalTheoryTheory.AFTransport
