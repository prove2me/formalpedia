-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.chi_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:59:38.074153+00:00
-- url     : https://prove2.me/submissions/8b003aba-bd90-4dad-8547-1d805d08f3db

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_d6.hex_af.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleIso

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
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution (ts : List (Deg k × R)) : ∀ (F G : GMod B R k), GIso F G →
    ∀ m, chi ts F m = chi ts G m := by
  induction ts with
  | nil =>
    intro F G φ m
    simp only [chi]
    rw [(φ.grEquiv m).length_eq]
  | cons p ts ih =>
    obtain ⟨d, s⟩ := p
    intro F G φ m
    simp only [chi]
    rw [ih _ _ (φ.quot s) m, ih _ _ (φ.ann s d) m]
end Formalism.MainNotions.V.Pf.V2.Calc
