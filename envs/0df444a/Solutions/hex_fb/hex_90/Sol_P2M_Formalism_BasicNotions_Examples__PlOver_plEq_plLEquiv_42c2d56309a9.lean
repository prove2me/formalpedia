-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__PlOver_plEq_plLEquiv_42c2d56309a9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:14:29.122136+00:00
-- url     : https://prove2.me/submissions/87de94c6-7c2f-43d7-8bf3-4efd85b6133b

import Definitions.hex_4b.hex_58.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlOver
import Definitions.hex_d8.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlLBridge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.PlOver
open NumberField IsDedekindDomain
variable (D : D7)
namespace Formalism.BasicNotions.Examples₂.PlOver
theorem _root_.solution (p : ℕ) [Fact p.Prime]
    (v : {v : HeightOneSpectrum (𝓞 D.what₂.LL) // ((p : ℕ) : 𝓞 D.what₂.LL) ∈ v.asIdeal}) :
    D.plEq (plLEquiv D p v).1 = v.1 := D.plEq.apply_symm_apply v.1
end Formalism.BasicNotions.Examples₂.PlOver
