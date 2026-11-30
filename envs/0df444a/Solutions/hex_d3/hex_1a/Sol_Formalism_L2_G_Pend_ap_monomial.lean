-- Prove2me | solution 1 for Formalism.L2.G.Pend.ap_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:21:27.321708+00:00
-- url     : https://prove2.me/submissions/6869a255-9267-4815-b1c3-559c348d9ff3

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open MvPolynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S] {K : Type} [Field K] [Algebra K S]
namespace Formalism.L2.G.Pend
theorem _root_.solution (R : MvPolynomial σ S) (m : σ →₀ ℕ) : ap R (monomial m 1) = facS S m * coeff m R := by
  unfold ap
  by_cases hm : m ∈ R.support
  · rw [Finset.sum_eq_single m]
    · rw [coeff_monomial, if_pos rfl, mul_one]
    · intro n _ hn
      rw [coeff_monomial, if_neg (Ne.symm hn), mul_zero, zero_mul]
    · intro h
      exact absurd hm h
  · rw [notMem_support_iff.1 hm, mul_zero]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [coeff_monomial, if_neg (fun h : m = n => hm (h ▸ hn)), mul_zero, zero_mul]
end Formalism.L2.G.Pend
