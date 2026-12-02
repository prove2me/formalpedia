-- Prove2me | solution 1 for Formalism.IndefR.Mult.good_parameter_second_base_space
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T13:04:54.258044+00:00
-- url     : https://prove2.me/submissions/a7cdac29-dc4f-430b-8f89-4e45abfbd29c

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
import Theorems.hex_42.hex_d6.Thm_Formalism_IndefR_Mult_goodPar_dualPar
import Theorems.hex_90.hex_f3.Thm_Formalism_IndefR_Mult_good_parameter_first_base_space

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
theorem _root_.solution (D : D7) (eta : D.what₂.Tau → ℚ) (h : ∀ τ, eta τ = 1 / 2 ∨ eta τ = -(1 / 2))
    (τ : D.what₂.Tau) :
    GoodPar (D.sp.Y 0).rank ((D.sp.Y 0).sig (tauE D τ)).1 ((D.sp.Y 0).sig (tauE D τ)).2
      (parB (tparHC D eta h) 0 τ) :=
  goodPar_dualPar (good_parameter_first_base_space D eta h τ)
end Formalism.IndefR.Mult
