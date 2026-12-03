-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.theta_power_of_first_layer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:57:35.075149+00:00
-- url     : https://prove2.me/submissions/aa452521-84b0-4bb8-a059-648d9a228a9f

import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Theorems.hex_5c.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_is_theta_zero_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions NumberField
namespace Formalism.L2.GlobalTheoryTheory
theorem _root_.solution {D : D7} {δ : ℂ} {e : TaylorLogMetric.FamE D} (h : GL3Theta.thPow D D.host.ccK δ e) : ThPow D δ e := by
  intro M _ hD N N' L L' hA hC ρ G hG
  have h2 := (h.2 M hD ρ).2 G ((is_theta_zero_iff _ _ _).2 hG) N N' L L' hA hC
  exact h2
end Formalism.L2.GlobalTheoryTheory
