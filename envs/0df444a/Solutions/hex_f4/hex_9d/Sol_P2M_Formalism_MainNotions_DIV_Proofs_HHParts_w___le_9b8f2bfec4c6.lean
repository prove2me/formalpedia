-- Prove2me | solution 1 for P2M_Formalism_MainNotions_DIV_Proofs_HHParts_w___le_9b8f2bfec4c6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:00:31.448172+00:00
-- url     : https://prove2.me/submissions/a890506e-38f7-4594-bf4b-4b79b4cadc6e

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_6f.hex_2e.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_b__nonneg_dfe184f8f012
import Theorems.hex_a7.hex_b3.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_n_pos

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
variable {L}
namespace Formalism.MainNotions.DIV.Proofs.HHParts
theorem _root_.solution (hN : SizeN L) : L.sc.w'' D.R.n ≤ L.sc.b' := by
  unfold Scale.w''
  apply div_le_self (b'_nonneg L)
  have := n_pos hN; have := L.sc.one_lt_alt; nlinarith
end Formalism.MainNotions.DIV.Proofs.HHParts
