-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LTE.geom_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:10:33.416455+00:00
-- url     : https://prove2.me/submissions/95967d1d-e0a9-4d77-94cb-ad6dfe2ea455

import Mathlib
import Definitions.hex_9a.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NatCastEqZeroOfNotDvd
import Theorems.hex_ba.hex_3c.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LTE_pow_nonneg__7f6771a07209
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.MainNotions.UnusedSlot80.LTE
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
private theorem v_finset_sum_nonneg_of_forall {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, 0 ≤ v (f i)) : 0 ≤ v (∑ i ∈ s, f i) :=
  Finset.sum_induction f (fun y => 0 ≤ v y)
    (fun a b ha hb => le_trans (le_min ha hb) (v.map_add a b))
    (by rw [AddValuation.map_zero]; exact le_top) h
end Formalism.MainNotions.UnusedSlot80.LTE
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LTE
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
namespace Formalism.MainNotions.UnusedSlot80.LTE
theorem _root_.solution {x : K} (hx : 0 ≤ v x) (k : ℕ) : 0 ≤ v (∑ j ∈ Finset.range k, x ^ j) :=
  v_finset_sum_nonneg_of_forall v _ _ (fun j _ => pow_nonneg' v hx j)
end Formalism.MainNotions.UnusedSlot80.LTE
