-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_flagIntegral_blockVandermonde_pos_2b3d8c4d78c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:19:57.862168+00:00
-- url     : https://prove2.me/submissions/dcb34574-1474-4f04-9f3b-e80c62da33e2

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_e6.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PFlagVandermondeHomogeneous
import Definitions.hex_40.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTermC
import Theorems.hex_dc.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Flag_blockVandermonde_ne_zero_737fbd71d1a2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (f N : ℕ) :
    0 < RestTerms.flagIntegral f N (RestTerms.blockVandermonde f N) := by
  unfold RestTerms.flagIntegral
  have hne : (RestTerms.blockVandermonde f N).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
    exact RestTerms.Flag.blockVandermonde_ne_zero f N
  refine Finset.sum_pos (fun α hα => ?_) hne
  have hc : coeff α (RestTerms.blockVandermonde f N) ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  refine mul_pos (mul_self_pos.mpr hc) ?_
  exact Finset.prod_pos fun i _ => by dsimp only; exact_mod_cast Nat.factorial_pos _
end GroundTheory.Heights₂.Heights.TheoremB
