-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.lE_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:27:07.115744+00:00
-- url     : https://prove2.me/submissions/518bd28e-d4d6-4722-9601-724b9d970d1a

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_94.hex_28.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_lE_plF
import Theorems.hex_c7.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_plF_plB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (D : D7) (z : slopeLatticeData.FinPl D.what₂.LL) :
    LChain2.lE z = SizeData₂.lwP (plB D z) * (D.what₂.places.ramIdx (plB D z) : ℝ) := by
  conv_lhs => rw [← plF_plB D z]
  exact lE_plF D _
end Formalism.L2.GlobalTheoryTheory.FamRec
