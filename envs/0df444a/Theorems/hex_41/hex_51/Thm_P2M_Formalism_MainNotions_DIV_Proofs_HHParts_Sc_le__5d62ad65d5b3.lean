-- Prove2me | Theorems.hex_41.hex_51.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_Sc_le__5d62ad65d5b3
-- name    : P2M_Formalism_MainNotions_DIV_Proofs_HHParts_Sc_le__5d62ad65d5b3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:26:41.155317+00:00
-- url     : https://prove2.me/theorems/4151d59b-d780-5112-9881-33c93546e1a2
-- title:
--   P2 M Formalism Main Notions DIV Proofs HHParts Sc le  5d62ad65d5b3: P2 M Formalism Main Notions DIV Proofs HHParts Sc le  5d62ad65d5b3
-- statement:
--   The P2 M Formalism Main Notions DIV Proofs HHParts Sc le  5d62ad65d5b3 construction uses the P2 M Formalism Main Notions DIV Proofs HHParts Sc le  5d62ad65d5b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ConstRankBaseLePolyFourth.lean#L114-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/ConstRankBaseLePolyFourth.lean#L114-L115

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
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

theorem P2M_Formalism_MainNotions_DIV_Proofs_HHParts_Sc_le__5d62ad65d5b3 (hN : SizeN L) (hK : SizeK L) (hDel : SizeDel L) : L.Sc ≤ szPol L * L.sc.b := by sorry

alias «Formalism».«MainNotions».«DIV».«Proofs».«HHParts».«Sc_le'» := P2M_Formalism_MainNotions_DIV_Proofs_HHParts_Sc_le__5d62ad65d5b3
