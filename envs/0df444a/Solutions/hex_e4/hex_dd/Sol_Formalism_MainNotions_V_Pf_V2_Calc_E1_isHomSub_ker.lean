-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E1.isHomSub_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:32:21.412647+00:00
-- url     : https://prove2.me/submissions/71de8206-7d89-4bb8-9d5d-0b550808495a

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence
import Theorems.hex_1f.hex_c7.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_isHomSub_of_cmp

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
namespace Formalism.MainNotions.V.Pf.V2.Calc.E1
theorem _root_.solution {G H : GMod B R k} (hG : DirectSum.IsInternal G.gr)
    (hH : DirectSum.IsInternal H.gr) (φ : G.M →ₗ[R] H.M)
    (hφ : ∀ m, ∀ x ∈ G.gr m, φ x ∈ H.gr m) : G.IsHomSub (LinearMap.ker φ) := by
  refine isHomSub_of_cmp G hG _ (fun x hx m => ?_)
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← hom_cmp hG hH φ hφ, hx, cmp_zero]
end Formalism.MainNotions.V.Pf.V2.Calc.E1
