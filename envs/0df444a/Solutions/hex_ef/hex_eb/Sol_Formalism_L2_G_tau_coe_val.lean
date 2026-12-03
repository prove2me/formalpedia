-- Prove2me | solution 1 for Formalism.L2.G.tau_coe_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:09:54.944662+00:00
-- url     : https://prove2.me/submissions/a85d2c0e-5f7f-43b4-850a-66a4a8504c66

import Definitions.hex_82.hex_ac.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_WLeWjOne
import Definitions.hex_09.hex_86.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_InstRecFillG
import Definitions.hex_22.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_GatRecStepFrob
import Definitions.hex_25.hex_65.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_TauTopPlacesIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.UG Formalism.MainNotions.G Formalism.FrobeniusOrbits
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.G
theorem _root_.solution (φ : Formalism.HC.Frame) (t : φ.A) : ((tau1P φ t : φ.Psi) : φ.GG) = φ.tau1 t := rfl
end Formalism.L2.G
