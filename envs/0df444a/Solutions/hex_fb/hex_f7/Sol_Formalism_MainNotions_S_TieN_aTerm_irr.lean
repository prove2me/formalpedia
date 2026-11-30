-- Prove2me | solution 1 for Formalism.MainNotions.S.TieN.aTerm_irr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:40:22.103081+00:00
-- url     : https://prove2.me/submissions/0d484be4-baf4-4b61-ba45-68c29b5dc60c

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_25.hex_59.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameFixingOrbitRelation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.TieN
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.S.TieN
theorem _root_.solution {D : D7} {X : TermTie D} (hA : ATie D X) (hJ : JtIrr D X) (u u' : D.what₂.Word) (t : D.s.Term u u')
    (h : ¬ D.s.relevant t) : D.s.aTerm u u' t = 0 :=
  hA u u' t (hJ u u' t h)
end Formalism.MainNotions.S.TieN
