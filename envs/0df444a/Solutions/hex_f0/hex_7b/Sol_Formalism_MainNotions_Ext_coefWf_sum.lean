-- Prove2me | solution 1 for Formalism.MainNotions.Ext.coefWf_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:46:47.310479+00:00
-- url     : https://prove2.me/submissions/ddc6d5cb-d634-4b7c-897a-58ee36daa212

import Definitions.hex_5c.hex_d2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CoefWfPhAt
import Definitions.hex_9b.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TestVectorMemSchwartzBruhat
import Definitions.hex_b2.hex_09.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementTranslationInvariantSeventh
import Definitions.hex_ec.hex_96.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CoefWfZero
import Theorems.hex_21.hex_61.Thm_Formalism_MainNotions_Ext_coefWf_zero
import Theorems.hex_4e.hex_7c.Thm_Formalism_MainNotions_Ext_coefWf_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
open Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3r7
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.MainNotions.Ext
theorem _root_.solution {σ ι : Type} (s : Finset ι) (f : ι → MvPowerSeries σ ℂ_[p]) (h : ∀ i ∈ s, CoefWf (f i)) :
    CoefWf (∑ i ∈ s, f i) :=
  Finset.sum_induction f CoefWf (fun _ _ => coefWf_add) coefWf_zero h
end Formalism.MainNotions.Ext
