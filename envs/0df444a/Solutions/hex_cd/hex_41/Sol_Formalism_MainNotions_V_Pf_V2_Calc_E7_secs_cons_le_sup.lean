-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E7.secs_cons_le_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:11:19.885556+00:00
-- url     : https://prove2.me/submissions/1cfacf95-8c3d-4197-aab0-52824ad0b15e

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_10.hex_41.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityInSection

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
open Formalism.MainNotions.V.Pf.V2.Calc.E7
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
namespace Formalism.MainNotions.V.Pf.V2.Calc.E7
theorem _root_.solution (δ : Deg k) (σ : R) (ts : List (Deg k × R)) :
    secs ((δ, σ) :: ts) ≤ Ideal.span {σ} ⊔ secs ts := by
  rw [secs, Ideal.span_le]
  rintro x ⟨d, hd⟩
  rcases List.mem_cons.1 hd with h | h
  · have : x = σ := congrArg Prod.snd h
    subst this
    exact Ideal.mem_sup_left (Ideal.subset_span rfl)
  · exact Ideal.mem_sup_right (Ideal.subset_span ⟨d, h⟩)
end Formalism.MainNotions.V.Pf.V2.Calc.E7
