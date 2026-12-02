-- Prove2me | solution 1 for Formalism.L2.G.Pend.facS_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:36:21.637141+00:00
-- url     : https://prove2.me/submissions/f9d0c813-ce41-4aa5-bd59-f95904d22558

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
variable {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S]
namespace Formalism.L2.G.Pend
theorem _root_.solution (n : σ →₀ ℕ) : facS S n = ∏ x, ((n x).factorial : S) :=
  Finset.prod_subset (Finset.subset_univ _) fun x _ hx => by
    rw [Finsupp.notMem_support_iff.1 hx, Nat.factorial_zero, Nat.cast_one]
end Formalism.L2.G.Pend
