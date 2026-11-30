-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman__fun_emb_549e71da508c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:51:18.117832+00:00
-- url     : https://prove2.me/submissions/376bc450-e171-4db0-93b7-3a9175eeaa9e

import Mathlib
import Definitions.hex_4b.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitLoc
import Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
import Theorems.hex_df.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_exists_locEmb_eq_6cc96fc5108f
import Theorems.hex_c3.hex_89.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_twistSub_le_twLocPart_4309e71487a8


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
variable {G B : SubSystem S x Ω} (hG : ∀ I, M₀.tilde 0 I = G.sub I)
  (hB : ∀ I, Submodule.span (chartRing S x I) (Set.range η) = B.sub I)
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution (K : Chart x) (z : ((G.twist (B.pow n)).twist (twistSys S x c)).sub K) :
    UT.toL (locEmb η M₀ K.1 K.2.2 (ιfun η M₀ n c hG hB K z)) = single ((n : ℤ), c) (z : Ω) :=
  (exists_locEmb_eq η M₀ ⟨K.1, K.2.1, Finset.subset_univ _⟩ K.2.2
    (twistSub_le_twLocPart η M₀ hG hB K n c z.2)).choose_spec.2
end GroundTheory.Heights₂.Heights.Kleiman
