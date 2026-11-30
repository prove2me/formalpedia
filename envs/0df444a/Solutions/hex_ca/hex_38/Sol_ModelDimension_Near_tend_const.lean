-- Prove2me | solution 1 for ModelDimension.Near.tend_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:45:51.517164+00:00
-- url     : https://prove2.me/submissions/414da506-36c1-4119-a39a-13bffc8b01ac

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv
import Theorems.hex_d5.hex_78.Thm_Formalism_L2_Pj_valV_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open Formalism.L2.Pj Filter Topology
variable (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {K : Type} [Field K] [Algebra V K]
  [IsFractionRing V K] {S : Type} [CommRing S] (ψ : S →+* K)
variable {V ψ}
namespace ModelDimension.Near
theorem _root_.solution (b : K) : Tend V ψ (fun _ => b) b := by
  intro c hc
  exact Filter.Eventually.of_forall fun _ => by
    show valV V (b - b) < valV V c
    rw [sub_self, map_zero]
    exact zero_lt_iff.mpr (valV_ne_zero hc)
end ModelDimension.Near
