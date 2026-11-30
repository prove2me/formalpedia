-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.restSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:52:44.459019+00:00
-- url     : https://prove2.me/submissions/eb59b7df-4677-46de-9cf2-0f192651befd

import Definitions.hex_f3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumPosOfPer
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
import Theorems.hex_de.hex_1b.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_facts
import Theorems.hex_3c.hex_5c.Thm_Formalism_MainNotions_SelectionLemmas_Pf_Ns_one_le
import Theorems.hex_08.hex_25.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restSum_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution : RestSum 1088 1 :=
  restSum_of fun p n' r K _ _ _ X hX hLa hk => ⟨sum_facts hX hLa hk, Ns_one_le hX⟩
end Formalism.MainNotions.SelectionLemmas.Pf
