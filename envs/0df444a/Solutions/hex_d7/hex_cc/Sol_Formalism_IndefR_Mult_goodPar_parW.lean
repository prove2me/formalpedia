-- Prove2me | solution 1 for Formalism.IndefR.Mult.goodPar_parW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:59:29.431156+00:00
-- url     : https://prove2.me/submissions/38cd7283-9363-4aae-8a41-b91ef68c0f8e

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
import Theorems.hex_ba.hex_5c.Thm_Formalism_IndefR_Mult_goodPar_of_enum
import Theorems.hex_2b.hex_b7.Thm_Formalism_IndefR_Mult_card_false_eq
import Theorems.hex_c4.hex_b5.Thm_Formalism_IndefR_Mult_lamAt_strictAnti
import Theorems.hex_15.hex_24.Thm_Formalism_IndefR_Mult_lamAt_half
import Theorems.hex_5a.hex_3a.Thm_Formalism_IndefR_Mult_holPar_kapW_eq
import Theorems.hex_85.hex_a8.Thm_Formalism_IndefR_Mult_card_lt_first

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta
open Formalism Formalism.IndefR Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.Mult
theorem _root_.solution (D : D7) (W : HSp D) (τ : D.what₂.Tau)
    (hr : (W.sig (tauE D τ)).1 + (W.sig (tauE D τ)).2 = D.R.r) :
    GoodPar D.R.r (W.sig (tauE D τ)).1 (W.sig (tauE D τ)).2 (parW W (wtOf D W) τ) := by
  show GoodPar D.R.r _ _ (holPar _ _ (kapW (D.hc τ) _ _))
  rw [holPar_kapW_eq _ _ _ hr]
  refine goodPar_of_enum _ _ (lamAt_strictAnti _) (lamAt_half _) (card_lt_first _ _ hr) ?_
  rw [card_false_eq, card_lt_first _ _ hr]
  omega
end Formalism.IndefR.Mult
