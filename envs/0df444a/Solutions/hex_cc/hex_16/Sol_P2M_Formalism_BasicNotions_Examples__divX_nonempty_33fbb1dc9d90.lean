-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__divX_nonempty_33fbb1dc9d90
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:23:04.45172+00:00
-- url     : https://prove2.me/submissions/346092dc-493d-46ff-a6b7-c49a2c2c78af

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_f2.hex_00.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleClassGroupCardPos
import Definitions.hex_cc.hex_3e.Def_P2M_Def_Formalism_LocalRingCardinality_SpanPowerMembership_SizeData__1ded82bdf0d2e4dc
import Definitions.hex_f9.hex_6f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_DivXExample
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (G : LocalGap H0) : Nonempty (DivX (exampleRecord G)) :=
  ⟨divXExample (exampleRecord G) rfl (fun _ => inferInstanceAs (Subsingleton Z0))⟩
end Formalism.BasicNotions.Examples₂
