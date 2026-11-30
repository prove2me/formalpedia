-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__ND_chain1_col_7aaab55c947a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:28:20.511133+00:00
-- url     : https://prove2.me/submissions/73e8d9f2-637c-4874-b91b-9d910207f9dd

import Definitions.hex_82.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialLocalDataRank
import Definitions.hex_04.hex_0d.Def_Formalism_CyclotomicNorms_StatementT
import Definitions.hex_0f.hex_51.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitDivisorGood
import Theorems.hex_16.hex_c2.Thm_P2M_Formalism_BasicNotions_Examples__ND_chain1_K_2e2efd23d682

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
namespace Formalism.BasicNotions.Examples₂.ND
theorem _root_.solution (z : ℂ) : (chain1 Tau).col (fun _ _ => z) = fun _ _ => z := by
  show (chain1 Tau).K 1 ((chain1 Tau).K 0 (fun _ _ => z)) = _
  rw [chain1_K, chain1_K]
end Formalism.BasicNotions.Examples₂.ND
