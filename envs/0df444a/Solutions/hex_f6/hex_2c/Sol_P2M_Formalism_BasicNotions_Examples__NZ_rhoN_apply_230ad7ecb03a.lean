-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_rhoN_apply_230ad7ecb03a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:39:24.831681+00:00
-- url     : https://prove2.me/submissions/97c3b658-4866-4fc4-a078-b90fa7433ab6

import Definitions.hex_01.hex_de.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ClassRecordRowDimensionZero
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop
import Definitions.hex_5c.hex_c4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColC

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
variable {R : Ranks} {Tau : Type} [Fintype Tau] (hc : Tau → HCParam R) (K : ClsPkg)
variable (T : ℕ) [hT : Fact T.Prime]
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (ι : Type) (a : (ZMod T)ˣ) (φ : FK ι) : rhoN T ι a φ = ((chiU T a : ℂˣ) : ℂ) • φ := rfl
end Formalism.BasicNotions.Examples₂.NZ
