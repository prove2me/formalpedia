-- Prove2me | solution 1 for PositivityTheory.CW.WeightedRepresentationMul.wrep_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:17:19.994321+00:00
-- url     : https://prove2.me/submissions/6d31c793-fc51-4168-98d7-1118c1cc5f81

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_bd.hex_ae.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_DerivativeContinuity
import Theorems.hex_9d.hex_39.Thm_PositivityTheory_CW_WeightedRepresentationMul_wrep_zero
import Theorems.hex_f7.hex_cd.Thm_PositivityTheory_CW_WeightedRepresentationMul_wrep_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open ReciprocityTheory.ChartRestriction.DS (actM casimirK)
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.WeightedRepresentationMul
variable {n : ℕ}
variable {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}
namespace PositivityTheory.CW.WeightedRepresentationMul
theorem _root_.solution {ι : Type} (s : Finset ι) (g : ι → Module.End ℂ (kfin ε σ)) (h : ∀ i ∈ s, WRep ε σ (g i)) :
    WRep ε σ (∑ i ∈ s, g i) :=
  Finset.sum_induction g (WRep ε σ) (fun _ _ => wrep_add) wrep_zero h
end PositivityTheory.CW.WeightedRepresentationMul
