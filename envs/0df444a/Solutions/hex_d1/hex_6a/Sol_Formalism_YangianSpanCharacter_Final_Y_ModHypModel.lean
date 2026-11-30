-- Prove2me | solution 1 for Formalism.YangianSpanCharacter.Final.Y_ModHypModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T17:23:36.81597+00:00
-- url     : https://prove2.me/submissions/c5ebedac-9724-468e-ab4c-04485d6ff16d

import Definitions.hex_45.hex_f4.Def_Formalism_YangianSpanCharacter_YangianRTTProofs_TransposeSymplecticShift
import Definitions.hex_16.hex_41.Def_Formalism_YangianSpanCharacter_YangianRTTProofs_RttRelation
import Definitions.hex_9c.hex_e3.Def_Formalism_YangianSpanCharacter_YangianRTTProofs_SymplecticTransposeEntryZeroOne
import Definitions.hex_28.hex_c1.Def_Formalism_YangianSpanCharacter_YangianRTTProofs_DiagonalEntryEqOfModularRelation
import Definitions.hex_43.hex_2b.Def_Formalism_YangianSpanCharacter_YangianRTTProofs_SpanCharacterIdentity
import Definitions.hex_60.hex_1b.Def_Formalism_YangianSpanCharacter_ModHypYangian
import Definitions.hex_5e.hex_25.Def_Formalism_YangianSpanCharacter_YangianRTTProofs_MinusFrameIdentity
import Definitions.hex_87.hex_4a.Def_Formalism_YangianSpanCharacter_YangianRTTProofs_TransposeJReversed
import Definitions.hex_fb.hex_8c.Def_Formalism_YangianSpanCharacter_YangianRTTProofs_TransposeJTransposeReal
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Theorems.hex_73.hex_2f.Thm_Formalism_YangianSpanCharacter_P_isLaxFamilyConstantModel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.YangianSpanCharacter Formalism.YangianSpanCharacter.Final
namespace Formalism.YangianSpanCharacter.Final
theorem _root_.solution : Formalism.YangianSpanCharacter.Y.ModHypModel := Formalism.YangianSpanCharacter.P.isLaxFamilyConstantModel
end Formalism.YangianSpanCharacter.Final
