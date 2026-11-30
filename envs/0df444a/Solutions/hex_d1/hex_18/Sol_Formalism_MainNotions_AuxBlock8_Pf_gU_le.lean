-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.gU_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:17:09.313283+00:00
-- url     : https://prove2.me/submissions/a242cc8d-787a-4f8a-93d7-25bfe811dba7

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_f8.hex_b5.Thm_Formalism_MainNotions_AuxBlock8_Pf_capU_bounds
import Theorems.hex_48.hex_87.Thm_Formalism_MainNotions_AuxBlock8_Pf_a_bounds
import Theorems.hex_ef.hex_29.Thm_Formalism_MainNotions_AuxBlock8_Pf_dl_nonneg
import Theorems.hex_8f.hex_25.Thm_Formalism_MainNotions_AuxBlock8_Pf_mem_TT_of_topsOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (hK : K.Nonneg) (a b : HH D → ℤ) (hW : InWin L a b)
    (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) (t0 : HH D) :
    gU X K a b p j t0 ≤ gam p * ∑ s ∈ topsOn X p t0, al L a s := by
  unfold gU
  refine le_trans (sub_le_self _ (dl_nonneg X K hK p hp t0)) (sub_le_self _ ?_)
  apply Finset.sum_nonneg
  intro s hs
  apply tsum_nonneg
  intro e
  split_ifs
  · apply le_min
    · exact div_nonneg (a_bounds P a b hW s (mem_TT_of_topsOn X p t0 s (Finset.mem_filter.1 hs).1)).2.2.2.1
        (by positivity)
    · exact (capU_bounds P X b (fun t ht => (hW t ht).2.2) p j hj s e).1
  · exact le_rfl
end Formalism.MainNotions.AuxBlock8.Pf
