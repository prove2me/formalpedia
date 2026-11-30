-- Prove2me | solution 1 for Formalism.MainNotions.J.RankMj_of_isot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:35:54.772246+00:00
-- url     : https://prove2.me/submissions/bd312344-7c1d-450c-8200-eabd95774113

import Definitions.hex_49.hex_e4.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVa
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_66.hex_69.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVb
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_85.hex_a0.Thm_Formalism_MainNotions_J_finrank_Mj_of_isot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {D : D7} (hI : Rows.IsotInternal D.what₂) (hR : Rows.IsotRank D.what₂) : RankMj D :=
  fun j hj => finrank_Mj_of_isot D.what₂ hI hR j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
end Formalism.MainNotions.J
