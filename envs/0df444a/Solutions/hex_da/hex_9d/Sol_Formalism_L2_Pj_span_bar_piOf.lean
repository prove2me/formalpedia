-- Prove2me | solution 1 for Formalism.L2.Pj.span_bar_piOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:08:00.352363+00:00
-- url     : https://prove2.me/submissions/8db69016-e0a0-4641-9240-0fe939baa83f

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Theorems.hex_b7.hex_18.Thm_Formalism_L2_Pj_span_piOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution (T : Core D) (h : LawsM T) (EX : ErrX D) (i : Fin 2) :
    Ideal.span {T.Q.H.bar (piOf T EX i)} = (halfI T i).map (T.Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) := by
  rw [← span_piOf T h EX i, Ideal.map_span, Set.image_singleton]
  try rfl
end Formalism.L2.Pj
