-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_thetaFamily_admissible_six_47b8b47fe21a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:58:05.154892+00:00
-- url     : https://prove2.me/submissions/ae64a55e-9231-4ee4-8329-1c0bb6a21dac

import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_15.hex_e6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFamilyAdmissibleThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.Inhab NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Classical.propDecidable
variable (D : D7)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution : Formalism.MainNotions.CayleySignature.RealConstantNonvanishing D (thetaG D) := fun _ _ _ =>
  ⟨fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
end Formalism.BasicNotions.Examples₂.NZ
