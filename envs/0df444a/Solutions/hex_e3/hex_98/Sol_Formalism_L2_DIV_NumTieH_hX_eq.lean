-- Prove2me | solution 1 for Formalism.L2.DIV.NumTieH.hX_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:45:03.228878+00:00
-- url     : https://prove2.me/submissions/a6ea3f00-8d3d-4833-a789-c3ec58bebbdb

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
import Definitions.hex_d6.hex_bf.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeNum
import Theorems.hex_0d.hex_2b.Thm_Formalism_L2_DIV_NumTieH_Lp_eq
import Theorems.hex_47.hex_c4.Thm_Formalism_L2_DIV_NumTieH_logHook_eq
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_8a.hex_9f.Thm_Formalism_L2_DIV_tauPl_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.NumTieH
open Formalism.BasicNotions Formalism.L2.DIV Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
namespace Formalism.L2.DIV.NumTieH
theorem _root_.solution (C : ℝ) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ D.R.m) :
    (ofRecord D L Del h0).hX C j = DV.L6lo D L C j := by
  have s : (∑ z : Bool × HH D, (ofRecord D L Del h0).logHook j z) =
      ∑ ρ : D.what₂.Tau, DV.logHook (D.R.sigW j).1 (DV.aPlus D j ρ) :=
    (Finset.sum_congr rfl (fun z _ => logHook_eq D L Del h0 h1 hj z)).trans
      ((tauPl_bijective D).sum_comp (fun ρ => DV.logHook (D.R.sigW j).1 (DV.aPlus D j ρ)))
  have e : (ofRecord D L Del h0).hX C j = (∑ z : Bool × HH D, (ofRecord D L Del h0).logHook j z) -
      C * (D.R.f : ℝ) * (D.R.nV : ℝ) ^ 2 * (ofRecord D L Del h0).Lp := rfl
  rw [e, s, Lp_eq]
  rfl
end Formalism.L2.DIV.NumTieH
