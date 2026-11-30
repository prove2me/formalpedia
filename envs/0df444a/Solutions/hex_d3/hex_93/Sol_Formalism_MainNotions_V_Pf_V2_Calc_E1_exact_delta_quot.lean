-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E1.exact_delta_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:10:24.60493+00:00
-- url     : https://prove2.me/submissions/2e619a39-495b-40c1-8091-d66d336e15d1

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence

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
open Formalism.MainNotions.V.Pf.V2.Calc.E1
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {F' F F'' : GMod B R k} (S : SES F' F F'') (s : R) (d : Deg k)
namespace Formalism.MainNotions.V.Pf.V2.Calc.E1
theorem _root_.solution : Function.Exact (delta S s d) (quotMap S.f s) :=
  SnakeLemma.exact_δ'_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (LinearMap.range (LinearMap.lsmul R F.M s)).mkQ (LinearMap.exact_map_mkQ_range _)
    _ _ (quotMap S.f s) (by ext x; rfl) (Submodule.mkQ_surjective _)
end Formalism.MainNotions.V.Pf.V2.Calc.E1
