-- Prove2me | solution 1 for Formalism.L2.Col.eigSum_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:00:55.417338+00:00
-- url     : https://prove2.me/submissions/072c738e-ea7c-44c2-bae8-c03e9a4993ae

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable {op : I → End K V}
namespace Formalism.L2.Col
theorem _root_.solution {C : (I → K) → Prop} {x : I → K} (hC : C x) (hx : Occurs op x) :
    eigSum op C ≠ ⊥ := fun h => hx (eq_bot_iff.2 ((eigAt_le_eigSum hC).trans h.le))
end Formalism.L2.Col
