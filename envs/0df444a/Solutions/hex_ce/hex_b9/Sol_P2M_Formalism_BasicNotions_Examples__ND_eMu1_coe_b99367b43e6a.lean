-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__ND_eMu1_coe_b99367b43e6a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:50.478232+00:00
-- url     : https://prove2.me/submissions/476140ff-cc16-4d61-8961-ebce853c0192

import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_96.hex_4b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_FmZeroHLatEmpty
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (Tau : Type) [Fintype Tau]
variable (T : ℕ) [hT : Fact T.Prime]
namespace Formalism.BasicNotions.Examples₂.ND
theorem _root_.solution (hT2 : T ≠ 2) (Dst : ℝ) (hD : 0 < Dst) (z : ℂ) :
    ((eMu1 Tau T hT2 Dst hD z : (baseColumnsAt Tau T Dst hD).Mram) : FU) = fun _ _ => z := rfl
end Formalism.BasicNotions.Examples₂.ND
