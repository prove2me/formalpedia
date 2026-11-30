-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.mem_thc_restr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:49:37.396135+00:00
-- url     : https://prove2.me/submissions/365416b8-ec2e-4dac-a13c-08efa5776fd5

import Definitions.hex_2e.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerTimesMonomial
import Definitions.hex_ec.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialMemSupported
import Theorems.hex_e3.hex_eb.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_late
import Theorems.hex_4b.hex_19.Thm_Formalism_MainNotions_SelectionLemmas_Pf_oldest_letter_in_segment


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hX : X.Hyp p K) (j : ℤ) (b : ℤ → ℕ) (x : ℤ) (hx : x ∈ X.toLate j) :
    X.thc p K j (X.restr j b) x = X.thc p K j b x := by
  classical
  obtain ⟨ho1, ho2⟩ := oldest_letter_in_segment p n' r K X hX j x hx
  unfold Dat.thc
  split_ifs with hW
  · rfl
  · have hl : X.F.oldest j x ∈ X.toLate j := (mem_late X j _).mpr ⟨ho1, hW⟩
    unfold Dat.restr
    rw [if_pos hl]
end Formalism.MainNotions.SelectionLemmas.Pf
