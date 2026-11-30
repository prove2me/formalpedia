-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.dist_pos_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T10:59:15.03705+00:00
-- url     : https://prove2.me/submissions/c5c62606-f7c3-40b7-b775-6ca46e771571

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Theorems.hex_89.hex_4e.Thm_Formalism_MainNotions_ColumnSystems_Pf_get_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {n' : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (TT : Finset (Fin n')) (j : Fin (numSeg TT)) (i : Fin (segS TT j)) :
    0 < (segDists TT j).get i ∧ (segDists TT j).get i < segG TT j := by
  obtain ⟨s, hs, hd⟩ := get_spec TT j i
  rw [← hd]
  exact ⟨hs.2.2.1, hs.2.2.2⟩
end Formalism.MainNotions.ColumnSystems.Pf
