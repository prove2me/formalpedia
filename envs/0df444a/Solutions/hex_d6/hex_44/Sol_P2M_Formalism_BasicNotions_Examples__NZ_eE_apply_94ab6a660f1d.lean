-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_eE_apply_94ab6a660f1d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:31:27.163029+00:00
-- url     : https://prove2.me/submissions/eb1f118c-4d2d-463e-aab0-115a867b87e0

import Definitions.hex_5c.hex_c4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColC
import Definitions.hex_64.hex_bb.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
variable (ι : Type) [Fintype ι] [DecidableEq ι]
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (φ : MuN ι) (c : ι) (y : Unit) : eE ι φ c y = φ c := rfl
end Formalism.BasicNotions.Examples₂.NZ
