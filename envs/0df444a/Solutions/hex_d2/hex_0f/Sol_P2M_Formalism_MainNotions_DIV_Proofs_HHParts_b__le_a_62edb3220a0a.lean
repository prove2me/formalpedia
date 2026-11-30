-- Prove2me | solution 1 for P2M_Formalism_MainNotions_DIV_Proofs_HHParts_b__le_a_62edb3220a0a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T10:58:45.751929+00:00
-- url     : https://prove2.me/submissions/b3703b38-291e-4bee-9ccc-14b97ea895ff

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_53.hex_52.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_a_nonneg
import Theorems.hex_2e.hex_9f.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_X__ec2de9612251

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.DIV.Proofs.HHParts
theorem _root_.solution : L.sc.b' ≤ L.sc.a := by
  unfold Scale.b'; exact div_le_self (a_nonneg L) (one_le_X' L)
end Formalism.MainNotions.DIV.Proofs.HHParts
