-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_orbit_interval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:02:20.466083+00:00
-- url     : https://prove2.me/submissions/c3db122f-c318-4221-9d41-5ad6abbb8621

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_ed.hex_48.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_unfold_card
import Theorems.hex_17.hex_a8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_toNat_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (L₂ K r : ℕ) (de h x : ℝ) (hL : L₂ ≤ n')
    (hg : IsGoodOrbit n' TT L₂ K r de h x) (y : ℤ) :
    ((Finset.Ico y (y + L₂)).filter fun t => posOf n' t ∈ TT).card ≤ K :=
  le_trans (bd_unfold_card TT y L₂ hL) (hg.1 _ (bd_toNat_lt y))
end Formalism.MainNotions.G.WittFrameLocaliserOrders
