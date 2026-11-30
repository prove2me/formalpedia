-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__ND_unitDivisor_good_7ea24a77d717
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:22.348914+00:00
-- url     : https://prove2.me/submissions/c77bda9b-d35f-4fbc-8dcc-8c75cebdcab3

import Definitions.hex_82.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialLocalDataRank
import Definitions.hex_04.hex_0d.Def_Formalism_CyclotomicNorms_StatementT
import Definitions.hex_0f.hex_51.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitDivisorGood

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
variable (K : Type) [Field K] [NumberField K] [StarRing K]
namespace Formalism.BasicNotions.Examples₂.ND
theorem _root_.solution : (div2 K).RR.Good ∧ ∀ u, ((div2 K).Nu u).Good :=
  ⟨oneHLat_good K, fun _ => oneHLat_good K⟩
end Formalism.BasicNotions.Examples₂.ND
