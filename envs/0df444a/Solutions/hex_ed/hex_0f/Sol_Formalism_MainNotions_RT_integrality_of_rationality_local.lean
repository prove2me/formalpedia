-- Prove2me | solution 1 for Formalism.MainNotions.RT.integrality_of_rationality_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:17:28.83853+00:00
-- url     : https://prove2.me/submissions/54ad4f83-0b9d-4146-816e-61291eb3e5f1

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_fc.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.GlobalTheoryTheory
variable (D : D7) (u : D.what₂.Word)
variable {D u}
namespace Formalism.MainNotions.RT
theorem _root_.solution (h : IntAtT D u) : LocalLatticeBases.HeckeIntegralLevelZero D u :=
  fun w hw hs v => h 0 (Nat.zero_le _) w hw hs v
end Formalism.MainNotions.RT
