-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_cf_locResS_065546844c95
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:41:47.192829+00:00
-- url     : https://prove2.me/submissions/ef901583-c617-4641-8ae5-ffe3e2a74d79

import Mathlib
import Definitions.hex_4b.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitLoc
import Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
import Theorems.hex_89.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_locEmb_locRes_483e11a5c0b2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Pointwise AddMonoidAlgebra
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {r : ℕ}
variable (η : Fin (r + 1) → Ω) (M₀ : FinGradedSub (S := S) (x := x) Ω) (n : ℕ) (c : ℤ)
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution (I J : StdCell N) (hI : I.1 ⊆ support x) (hJ : J.1 ⊆ support x) (h : I.1 ⊆ J.1)
    (w : LocMod (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀) I.1) :
    cf η M₀ n c J.1 hJ (locResS I J h w) = cf η M₀ n c I.1 hI w := by
  change (UT.toL (locEmb η M₀ J.1 hJ (locRes h w))).coeff _ = (UT.toL (locEmb η M₀ I.1 hI w)).coeff _
  rw [locEmb_locRes η M₀ hI hJ h w]
end GroundTheory.Heights₂.Heights.Kleiman
