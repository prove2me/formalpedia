-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.Std.fg_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:23:45.888151+00:00
-- url     : https://prove2.me/submissions/413dcd65-0ccc-4630-b63c-eb5fd2070fcf

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
import Theorems.hex_34.hex_60.Thm_Formalism_MainNotions_V_Pf_V2_Calc_deg_induction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {𝒜 : Deg k → Submodule B R}
namespace Formalism.MainNotions.V.Pf.V2.Calc
namespace Std
theorem _root_.solution [IsLocalRing B] (h : Std 𝒜) (m : Deg k) : (𝒜 m).FG := by
  by_cases hm : 0 ≤ m
  · refine deg_induction (P := fun m => (𝒜 m).FG) ?_ ?_ m hm
    · rw [h.zero, LinearMap.range_eq_map]
      exact Submodule.FG.map _ Module.Finite.fg_top
    · intro m i hm ih
      rw [h.gen m i hm]
      exact ih.mul (h.fg i)
  · rw [h.nonneg m hm]
    exact Submodule.fg_bot
end Std
end Formalism.MainNotions.V.Pf.V2.Calc
