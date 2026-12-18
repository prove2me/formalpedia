-- Prove2me | solution 1 for Formalism.SlopeId.muZero_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:27:35.567499+00:00
-- url     : https://prove2.me/submissions/5bbb2d81-c2db-47b7-8576-95b7b48c0e82

import Definitions.hex_5a.hex_bc.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HhOfInputs
import Definitions.hex_c6.hex_50.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeWire
import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_5b.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_LogXLowerFamilyOfTheorems
import Definitions.hex_29.hex_c4.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_LinkedMeasures_SlopeId
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_7b.hex_6a.Thm_Formalism_L2_DIV_Wire_za_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.SlopeId
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory
namespace Formalism.SlopeId
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : J.MuZero Fm := Formalism.L2.DIV.Wire.za_of Fm
end Formalism.SlopeId
