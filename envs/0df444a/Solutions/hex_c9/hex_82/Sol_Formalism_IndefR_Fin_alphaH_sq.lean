-- Prove2me | solution 1 for Formalism.IndefR.Fin.alphaH_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:29:22.055725+00:00
-- url     : https://prove2.me/submissions/9d0c5c92-81f4-4ad4-bdcf-7ac3cfb32c14

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_0e.hex_80.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Ranks}
namespace Formalism.IndefR.Fin
theorem _root_.solution (H : Host R) :
    alphaH H * (alphaH H - 1) = -(((H.d + 1) / 4 : ℕ) : H.E) := by
  have hd16 : H.d % 16 = 7 := H.hyp.2.2.2.1
  have hb : H.sqrtMinusD ^ 2 = -(H.d : H.E) := H.sqd_sq
  have h4 : ((H.d + 1) / 4 : ℕ) * 4 = H.d + 1 := by omega
  have h4' : ((((H.d + 1) / 4 : ℕ) : H.E)) * 4 = (H.d : H.E) + 1 := by exact_mod_cast h4
  unfold alphaH
  linear_combination (1 / 4 : H.E) * hb + (1 / 4 : H.E) * h4'
end Formalism.IndefR.Fin
