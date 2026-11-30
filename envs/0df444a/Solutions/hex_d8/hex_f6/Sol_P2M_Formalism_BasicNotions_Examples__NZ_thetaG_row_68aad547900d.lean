-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_thetaG_row_68aad547900d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:58:16.628944+00:00
-- url     : https://prove2.me/submissions/7fa9bd34-ee7a-407c-bb12-ef37b463bbe7

import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_15.hex_e6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFamilyAdmissibleThree
import Theorems.hex_db.hex_d8.Thm_P2M_Formalism_BasicNotions_Examples__NZ_rowQ_rowJ_db9c7f0239cf
import Theorems.hex_41.hex_f1.Thm_P2M_Formalism_BasicNotions_Examples__NZ_inner_rowJ_092cae4ce6bc
import Theorems.hex_02.hex_68.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thetaG_mY_95df8ba4305a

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
theorem _root_.solution : (thetaG D).TieRowIsom := fun μ j _ x y => by
  unfold ThetaX.petY
  rw [thetaG_mY, one_mul]
  exact (inner_rowJ D μ j x (rowJ D μ j y)).trans (by rw [rowQ_rowJ])
end Formalism.BasicNotions.Examples₂.NZ
