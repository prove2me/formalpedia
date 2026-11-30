-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.sum_kapv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:37:23.194629+00:00
-- url     : https://prove2.me/submissions/238dea54-b59d-4109-8975-6eed037f58c1

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Theorems.hex_17.hex_df.Thm_Formalism_MainNotions_AuxBlock8_Pf_sum_box_product_eq_mean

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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (X : Inst D L) (K : Consts) (Cm : ℝ) (N : NumMean D L K Cm) (h2 : Conclusion2 D L X K)
    (p : ℕ) (hc : Cand D L K p) (t0 : HH D) (ht0 : t0 ∈ goodReps X p) :
    ∑ a ∈ box D (winA D L.sc), ∑ b ∈ box D (winB D K L.sc), kapv X K a b p t0 ≤
      ((box D (winA D L.sc)).card : ℝ) * ((box D (winB D K L.sc)).card : ℝ) *
        ((Nv X p t0 : ℝ) * L.sc.x ^ (-12 : ℝ)) := by
  rw [show (∑ a ∈ box D (winA D L.sc), ∑ b ∈ box D (winB D K L.sc), kapv X K a b p t0) = _ from
    sum_box_product_eq_mean K Cm N p t0 (fun a b => kapLoc X K p (addOrderOf (hP D p)) (topsPos D p t0) a b)]
  have hm := (h2 p hc t0 ht0).1
  exact mul_le_mul_of_nonneg_left hm (by positivity)
end Formalism.MainNotions.AuxBlock8.Pf
