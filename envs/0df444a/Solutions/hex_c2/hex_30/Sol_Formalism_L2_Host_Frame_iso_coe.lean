-- Prove2me | solution 1 for Formalism.L2.Host.Frame.iso_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:23:38.499857+00:00
-- url     : https://prove2.me/submissions/a66ed797-7a90-46d5-8e33-a9c194da83f1

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism.L2.Host.Frame
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} (T : Frame H)
namespace Formalism.L2.Host.Frame
theorem _root_.solution (x : H.E) : ((T.iso x : H.EQ) : Qb) = T.j x := rfl
end Formalism.L2.Host.Frame
